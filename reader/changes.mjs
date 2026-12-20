// A source comparison, independent of the certificate. Keep it usable offline
// during editing, before the article has a Lean project or a report.
import {createRequire} from 'node:module';
import {escape, sourcePin} from './reader.mjs';

function edits(before, after) {
  // Sites that only embed the normal reader need no diff dependency.
  const {diffLines, diffWordsWithSpace} = createRequire(import.meta.url)('diff');
  const parts = diffLines(before, after, {timeout: 3000}) ??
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
      return {count, html: `<div class="${tag}"><b>${label} · ${count ? 'L' + range : '—'}</b><pre><code>${html}</code></pre>${text && !text.endsWith('\n') ? '<small>No final newline</small>' : ''}</div>`};
    };
    const old = side(a, left, 'del'), current = side(b, right, 'ins');
    left += old.count;
    right += current.count;
    changes.push({old, current});
  }
  return changes;
}

export function renderChanges({before, source, title, article}) {
  const changes = edits(before.replace(/\r\n/g, '\n'), source.replace(/\r\n/g, '\n'));
  const total = side => changes.reduce((n, c) => n + c[side].count, 0);
  return `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Source changes · ${escape(title)}</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f5f6f8;color:#182b3c;font:16px/1.5 system-ui,sans-serif}
main{max-width:1180px;margin:auto;padding:2rem 4%}a{color:#145c85;text-underline-offset:3px}
header,nav{display:flex;align-items:center;justify-content:space-between;gap:1em;flex-wrap:wrap}
h1{font:2rem Georgia,serif;margin:1.6rem 0 .4rem}p,small,footer{color:#506478}
section{margin:1.5rem 0;border:1px solid #d5dee5;border-radius:10px;background:white;overflow:hidden}
section:target{outline:2px solid #4076a2}nav,section div{padding:.75rem 1rem}
nav{font-size:.88rem}article{display:grid;grid-template-columns:repeat(2,minmax(0,1fr))}
.del{background:#fff2ef;color:#972e26}.ins{background:#e8f7f3;color:#106452}
pre{white-space:pre-wrap;overflow-wrap:anywhere;tab-size:3;margin:.6rem 0;color:#192637;font:14px/1.65 monospace}
del{background:#ffcbc2}ins{background:#aae9d6}footer{font-size:.85rem;overflow-wrap:anywhere}
@media(max-width:720px){article{grid-template-columns:100%}}@media print{section{break-inside:avoid}}
</style></head><body><main>
<header><strong>Leanify / Source changes</strong>${article ? `<a href="${escape(article)}">Back to article</a>` : ''}</header>
<h1>${escape(title)}</h1>
<p>LaTeX source comparison only. Review each edit for mathematical meaning. A change does not establish that a statement parses or has been proved.</p>
<strong>${changes.length ? `${changes.length} changed block${changes.length === 1 ? '' : 's'} · −${total('old')} lines · +${total('current')} lines` : 'No source changes'}</strong>
${changes.map(({old, current}, i) => `<section id="edit-${i+1}"><nav>
<a href="#edit-${i+1}">Edit ${i+1} · ${!old.count ? 'Added' : !current.count ? 'Removed' : 'Changed'}</a>
${i+1 < changes.length ? `<a href="#edit-${i+2}">Next edit ↓</a>` : '<a href="#">Top ↑</a>'}</nav>
<article>${old.html}${current.html}</article></section>`).join('')}
<footer>Original <code>${sourcePin(before)}</code> · Edited <code>${sourcePin(source)}</code> · CRLF and LF are treated alike.</footer>
</main></body></html>\n`;
}
