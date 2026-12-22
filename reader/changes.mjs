// A source comparison, independent of the certificate. Keep it usable offline
// during editing, before the article has a Lean project or a report.
import {createRequire} from 'node:module';
import {blankMarks, escape, sourcePin} from './reader.mjs';
import {articleBlocks, lenient, parseArticle, renderArticle} from './article.mjs';

function edits(before, after) {
  // Sites that only embed the normal reader need no diff dependency.
  const {diffLines, diffWordsWithSpace} = createRequire(import.meta.url)('diff');
  const parts = diffLines(before, after, {maxEditLength: 6000}) ??
    [{removed: true, value: before}, {added: true, value: after}];
  const changes = [];
  let left = 1, right = 1;
  for (let i = 0; i < parts.length;) {
    const part = parts[i++];
    if (!part.added && !part.removed) {
      left += part.count;
      right += part.count;
      continue;
    }
    let a = part.removed ? part.value : '', b = part.added ? part.value : '';
    if (part.removed && parts[i]?.added) b = parts[i++].value;
    // Bound the cost of a long replacement. Always show the full text.
    const words = a && b && diffWordsWithSpace(a, b, {maxEditLength: 600, timeout: 250});
    const side = (text, start, tag) => {
      const count = text ? text.split('\n').length - Number(text.endsWith('\n')) : 0;
      const range = count > 1 ? `${start}–${start + count - 1}` : start;
      const html = words ? words.map(w => {
        if (tag === 'del' ? w.added : w.removed) return '';
        const value = escape(w.value);
        return w.added || w.removed ? `<${tag}>${value}</${tag}>` : value;
      }).join('') : `<${tag}>${escape(text)}</${tag}>`;
      const label = tag === 'del' ? 'Original' : 'Edited';
      return {start, count, text, html: `<div class="${tag}"><b>${label} · ${count ? 'L' + range : '—'}</b><pre><code>${html}</code></pre>${text && !text.endsWith('\n') ? '<small>No final newline</small>' : ''}</div>`};
    };
    const old = side(a, left, 'del'), current = side(b, right, 'ins');
    left += old.count;
    right += current.count;
    changes.push({old, current});
  }
  return changes;
}

function explain(change, checks, note) {
  const {old, current} = change;
  const overlaps = side => row => side.count && row.line < side.start + side.count &&
    (row.endLine ?? row.line) >= side.start;
  const reasons = [];
  if (note) reasons.push(`<b>Editor’s reason</b> ${escape(note)}`);
  const findings = checks?.before?.findings.filter(overlaps(old)) ?? [];
  for (const f of findings) reasons.push(`<b>Original warning · L${f.line}</b> ${escape(f.message)}`);
  if (!old.count && /^\\usepackage(?:\[[^\]]*\])?\{leanify\}$/.test(current.text.trim()))
    reasons.push('<b>LaTeX integration</b> Loads Leanify so the author can see findings while typesetting. This is optional for command-line checking.');
  if (!reasons.length) reasons.push('No reason recorded. This change may be editorial.');
  const after = checks?.after;
  for (const s of after?.sentences.filter(overlaps(current)) ?? []) {
    if (s.outcome === 'compiled' && (s.claims?.length || s.definitions?.length))
      reasons.push(`<b>Edited · L${s.line}</b> Leanify read ${s.definitions?.length ? 'a definition' : 'a claim'} here.`);
  }
  for (const f of after?.findings.filter(overlaps(current)) ?? [])
    reasons.push(`<b>Edited warning · L${f.line}</b> ${escape(f.message)}`);
  return [...new Set(reasons)].map(r => `<div>${r}</div>`).join('');
}

// Locate each edit in the unmarked document. Use whole rendered passages so
// neither draft's KaTeX, numbering or references are split by diff markup.
function passages(source, bibliography, config) {
  const shown = blankMarks(source, config.marks);
  const paper = parseArticle(shown, bibliography, config);
  const starts = [0];
  for (const m of shown.matchAll(/\n/g)) starts.push(m.index + 1);
  const visible = b => !['comment', 'layout'].includes(b.kind);
  const blocks = articleBlocks(paper).filter(visible);
  function locate({start, count}) {
    const from = starts[start - 1] ?? shown.length;
    const to = starts[start + count - 1] ?? shown.length;
    const hits = b => b.start < to && b.end > from;
    const roots = paper.blocks.filter(b => visible(b) && hits(b));
    if (roots.length !== 1) return roots;
    // Narrow to a paragraph inside a theorem when only its wording changed.
    const inside = blocks.filter(b => hits(b) && b.start >= roots[0].start && b.end <= roots[0].end);
    const content = shown.slice(from, to).trim();
    const first = from + shown.slice(from, to).indexOf(content);
    return [inside.reverse().find(b => b.start <= first && b.end >= first + content.length) ?? roots[0]];
  }
  return {paper, locate, next: line => blocks.find(b => b.start >= (starts[line - 1] ?? shown.length))};
}

function review({before, source, changes, bibliography, config, figureURL, originalDate, sourceDate}) {
  const saved = [lenient.on, lenient.skipped];
  lenient(true);
  try {
    const edited = passages(source, bibliography, config);
    const opts = {...config, verificationAnchor: '', figureURL};
    let original, notice = '';
    const previous = new Map();
    try {
      original = passages(before, bibliography, config);
      renderArticle(original.paper, {...opts, sourceDate: originalDate, decorateBlock(b, html) {
        // Old anchors and links must never resolve to the edited result.
        previous.set(b, html.replace(/ (?:id|data-passage|href)="[^"]*"/g, ''));
        return html;
      }});
    } catch (e) {
      original = undefined;
      notice = `<p>Original passages unavailable. ${escape(e.message)} Compare the original in the source view.</p>`;
    }
    const placed = new Map(), tail = [], sourceOnly = [];
    const entry = b => {
      if (!placed.has(b)) placed.set(b, {notes: [], changed: false});
      return placed.get(b);
    };
    for (const [i, change] of changes.entries()) {
      const {old, current, why} = change;
      const targets = current.count ? edited.locate(current) : [];
      const prior = old.count && original ? original.locate(old).map(b => previous.get(b)).join('') : '';
      const heading = !old.count ? 'Added' : !current.count ? 'Removed' : 'Changed';
      const card = `<aside class="review-note" id="review-${i+1}"><nav><a href="#edit-${i+1}">Edit ${i+1} · ${heading} · Source</a>
        ${i+1 < changes.length ? `<a href="#review-${i+2}">Next edit ↓</a>` : '<a href="#">Top ↑</a>'}</nav>
        ${prior ? `<div class="review-old"><strong>Original</strong>${prior}</div>` : ''}
        <div class="review-why">${why}</div></aside>`;
      if (!prior && !targets.length) {
        sourceOnly.push(card);
        continue;
      }
      const next = targets[0] ?? edited.next(current.start);
      if (next) entry(next).notes.push(card);
      else tail.push(card);
      for (const b of targets) entry(b).changed = true;
    }
    const html = renderArticle(edited.paper, {...opts, sourceDate, decorateBlock(b, html) {
      const info = placed.get(b);
      if (!info) return html;
      return info.notes.join('') + (info.changed ? `<div class="review-new"><strong>Edited</strong>${html}</div>` : html);
    }});
    const other = sourceOnly.length ? `<details class="review-other"><summary>Edits without a rendered passage (${sourceOnly.length})</summary>${sourceOnly.join('')}</details>` : '';
    return notice + other + html + tail.join('');
  } catch (e) {
    return `<p>Rendered comparison unavailable. ${escape(e.message)} See the source changes below.</p>`;
  } finally { [lenient.on, lenient.skipped] = saved; }
}

export function renderChanges({before, source, title, article, checks, notes, bibliography = '', config = {}, figureURL, originalDate, sourceDate, styles = []}) {
  before = before.replace(/\r\n/g, '\n');
  source = source.replace(/\r\n/g, '\n');
  const changes = edits(before, source);
  if (notes && (notes.original !== sourcePin(before) || notes.edited !== sourcePin(source) ||
      !Array.isArray(notes.reasons) || notes.reasons.length !== changes.length ||
      notes.reasons.some(r => typeof r !== 'string' || !r.trim())))
    throw new Error('Review notes must match both source pins and give one reason per edit.');
  for (const [i, c] of changes.entries()) c.why = explain(c, checks, notes?.reasons[i]);
  const rendered = changes.length ? review({before, source, changes, bibliography, config, figureURL, originalDate, sourceDate}) : '';
  const inContext = rendered.includes('id="review-1"');
  const total = side => changes.reduce((n, c) => n + c[side].count, 0);
  return `<!doctype html>
<html lang="en" data-theme="light"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Source changes · ${escape(title)}</title>
${styles.map(href => `<link rel="stylesheet" href="${escape(href)}">`).join('')}
<style>
html{scroll-behavior:auto;scroll-padding-top:12px}
*{box-sizing:border-box}body{margin:0;background:#f5f6f8;color:#182b3c;font:16px/1.5 system-ui,sans-serif}
main{max-width:1180px;margin:auto;padding:2rem 4%}a{color:#145c85;text-underline-offset:3px}
main>header,nav{display:flex;align-items:center;justify-content:space-between;gap:1em;flex-wrap:wrap}
main>h1{font:2rem Georgia,serif;margin:1.6rem 0 .4rem}main>p,small,footer{color:#506478}
.source-edit{margin:1.5rem 0;border:1px solid #d5dee5;border-radius:10px;background:white;overflow:hidden}
.source-edit:target,.review-note:target{outline:2px solid #4076a2}nav,.del,.ins,.review-why{padding:.75rem 1rem}
nav,.review-why,.review-new>strong,.review-old>strong{font:15px/1.5 system-ui,sans-serif}
.review-why{background:#edf4fc;color:#213f58;overflow-wrap:anywhere}
.review-why div+div{margin-top:.55rem}.review-other summary{cursor:pointer;color:#145c85}
.review-note{background:#fff;border:1px solid #c8d8e6;border-radius:6px;margin:1.5em 0 0;font-style:normal}
.review-old,.review-new{padding:1rem;border-left:4px solid;overflow-wrap:anywhere;overflow-x:auto}
.review-old{background:#fff1ee;border-color:#b43e31}.review-new{background:#e2f6ef;border-color:#12806a;margin-bottom:1em}
.review-old>strong{color:#972e26}.review-new>strong{color:#106452}
.mirror-full-article{max-width:820px;background:white;margin:1.5em auto;padding:clamp(1rem,4vw,3rem);color:#182b3c}
.source-edit>article{display:grid;grid-template-columns:repeat(2,minmax(0,1fr))}
.del{background:#fff2ef;color:#972e26}.ins{background:#e8f7f3;color:#106452}
pre{white-space:pre-wrap;overflow-wrap:anywhere;tab-size:3;margin:.6rem 0;color:#192637;font:14px/1.65 monospace}
del{background:#ffcbc2}ins{background:#aae9d6}footer{font-size:.85rem;overflow-wrap:anywhere}
@media(max-width:720px){.source-edit>article{grid-template-columns:100%}}@media print{.source-edit{break-inside:avoid}}
</style></head><body><main>
<header><strong>Leanify / Source changes</strong>${article ? `<a href="${escape(article)}">Back to article</a>` : ''}</header>
<h1>${escape(title)}</h1>
<p>Review the passages in context. Warnings describe the original or edited lines. They do not prove an edit was necessary or preserved the meaning.</p>
<strong>${changes.length ? `${changes.length} changed block${changes.length === 1 ? '' : 's'} · −${total('old')} lines · +${total('current')} lines` : 'No source changes'}</strong>
${inContext ? '<nav><a href="#review-1">First edit ↓</a><a href="#source">Compare LaTeX source</a></nav>' : ''}
${rendered}
<h2 id="source">LaTeX source</h2>
${changes.map(({old, current, why}, i) => `<section class="source-edit" id="edit-${i+1}"><nav>
<a href="#edit-${i+1}">Edit ${i+1} · ${!old.count ? 'Added' : !current.count ? 'Removed' : 'Changed'}</a>
${inContext ? `<a href="#review-${i+1}">In article ↑</a>` : ''}
${i+1 < changes.length ? `<a href="#edit-${i+2}">Next edit ↓</a>` : '<a href="#">Top ↑</a>'}</nav>
<div class="review-why">${why}</div><article>${old.html}${current.html}</article></section>`).join('')}
<footer>Original <code>${sourcePin(before)}</code> · Edited <code>${sourcePin(source)}</code> · CRLF and LF are treated alike.</footer>
</main></body></html>\n`;
}
