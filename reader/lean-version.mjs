// The Lean version of a certified article: every definition and every claim that
// Leanify reads, as Lean states it, in the order of the article, each with the place of
// its proof. It is one Lean text, made from the certificate's report
// (`<article>.leanify.json`), so it shows exactly what was certified: a file to download,
// and the same file as a page, with line numbers and links. It is a listing to read, as
// Lean prints the statements; the files that Lean checks are those beside the article.
import {brandHTML} from './reader.mjs';

const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const short = name => String(name ?? '').split('.').pop();
const indent = code => String(code).split('\n').map(l => '  ' + l).join('\n');
const capital = s => s.charAt(0).toUpperCase() + s.slice(1);

/**
 * Lean code as HTML, with every name of a definition of the article made into `link(name)`.
 * A name that the code itself binds (`∀ (e : ℝ)`, `fun d =>`) is a variable there, not the
 * definition.
 */
export function linkDefinitions(code, names, link) {
  const bound = new Set();
  for (const m of String(code).matchAll(/(?:∀|∃!?|fun|λ|∫)\s*((?:\([^()]*\)\s*)+|[A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)/g))
  for (const group of m[1].startsWith('(') ? m[1].matchAll(/\(([^():]*)/g) : [[, m[1]]])
    for (const v of group[1].trim().split(/\s+/)) bound.add(v);
  let out = '', at = 0;
  for (const m of String(code).matchAll(/[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*/g)) {
    out += esc(code.slice(at, m.index));
    out += names.has(m[0]) && !bound.has(m[0]) ? link(m[0]) : esc(m[0]);
    at = m.index + m[0].length;
  }
  return out + esc(code.slice(at));
}

/** The declaration that holds the argument: an entry of the certificate that only hands
    over to one lemma (`exact Bridge.claim7`) is followed to that lemma. */
export function argumentOf(name, proofs) {
  const p = proofs[name];
  if (!p) return null;
  const next = p.uses.length === 1 && p.code.split('\n').length <= 8 ? proofs[p.uses[0]] : null;
  return next ? {name: p.uses[0], ...next} : {name, ...p};
}

/**
 * The printed heading of every result of a rendered reader page, by its label:
 * `{html, text}`, as `Lemma 2.1 (Coupling representation)`. A formula of a heading is its
 * source between dollars in `text`.
 */
export function resultHeadings(html, report) {
  const byId = {};
  for (const m of html.matchAll(/<section class="article-result"[^>]*\bid="article-([^"]+)"[^>]*><h[34]>(.*?)<\/h[34]>/gs)) {
    const heading = m[2].replace(/<\/?(?:a|button)\b[^>]*>/g, '').replace(/\.\s*$/, '').trim();
    const text = heading.replace(/<span class="katex-html".*?<\/span>(?=<\/span>)/gs, '').replace(/<annotation[^>]*>(.*?)<\/annotation>/gs, '\u0001$1\u0002')
      .replace(/<math.*?\u0001(.*?)\u0002.*?<\/math>/gs, '$$$1$$').replace(/<[^>]+>/g, '').replace(/&#39;/g, "'").replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&').replace(/\u200b/g, '').replace(/\s+/g, ' ').trim();
    byId[m[1]] = {html: heading, text};
  }
  return Object.fromEntries(report.sentences.filter(s => s.label)
    .map(s => [s.label, byId[s.label.replace(/[^A-Za-z0-9]+/g, '-')]]).filter(([, h]) => h));
}

/**
 * The sections of the Lean version, in the order of the article. A section is a result,
 * its proof, or a stretch of running text; `headings` maps the label of a result to its
 * printed heading (`{text, html}`). An item is a definition or a claim.
 */
export function leanSections(report, {headings = {}, proofs = {}} = {}) {
  const sections = [];
  let last = null;
  for (const s of report.sentences) {
    if (s.outcome !== 'compiled' || !((s.definitions ?? []).length + (s.claims ?? []).length)) continue;
    let section = sections.at(-1);
    if (!section || section.env !== s.env) {
      const named = headings[s.label];
      const result = s.environment !== 'text' && s.environment !== 'proof';
      if (result) last = {label: s.label, title: named?.text ?? `${capital(s.environment)} ${s.label}`, html: named?.html};
      section = result ? {env: s.env, kind: 'result', label: s.label, title: last.title, html: last.html, items: []}
        : s.environment === 'proof' ? {env: s.env, kind: 'proof', label: '', title: last ? `Proof of ${last.title}` : 'Proof', html: last?.html ? `Proof of ${last.html}` : undefined, items: []}
        : {env: s.env, kind: 'text', label: '', title: 'Running text', items: []};
      // (running text is one environment for the whole article: the place in the list names a section)
      section.id = sections.length + 1;
      sections.push(section);
    }
    const proof = item => {
      const entry = short(item.justification);
      return {entry: item.justification ?? '', argument: argumentOf(entry, proofs), record: proofs[entry] ?? null};
    };
    for (const i of s.definitions ?? []) {
      const d = report.definitions[i];
      section.items.push({kind: 'definition', index: i, sentence: s.index, line: s.line, name: d.name, symbol: d.symbol || d.name,
        code: d.undefined ? `-- ${d.name}: used by the article, not defined in it` : `def ${d.name} :=\n${indent(d.lean)}`, ...proof(d)});
    }
    for (const k of s.claims ?? []) {
      const c = report.claims[k];
      section.items.push({kind: 'claim', index: k, sentence: s.index, line: s.line, role: c.role, status: c.status, reading: c.reading,
        premises: c.premises, code: `theorem claim${k} :\n${indent(c.lean)}`, ...proof(c)});
    }
  }
  return sections;
}

const verified = {text: 'proved, derived from the claims it cites', companion: 'proved', quoted: 'quoted from the literature and assumed',
  unverified: 'not verified', refuted: 'false as stated, refuted'};
const where = item => item.argument ? `${item.argument.file}, line ${item.argument.line} (${item.argument.name})` : item.entry;

/**
 * The lines of the Lean version, each as text and as HTML. The HTML of a line has the same
 * text, with a class for what it is and its links: `reader` is the address of the reader
 * page, `source` the address under which the Lean files are found.
 */
function leanLines(report, sections, {title, folder = '', sourceURL = '', reader = '', source = ''}) {
  const claims = report.claims.length, proved = report.claims.filter(c => c.status === 'text' || c.status === 'companion').length;
  const lines = [];
  const plain = (text, cls) => { for (const l of text.split('\n')) lines.push({text: l, html: cls && l ? `<span class="${cls}">${esc(l)}</span>` : esc(l)}); };
  // a line made of pieces: a piece is text, or `[text, html]`
  const pieces = (...parts) => ({text: parts.map(p => Array.isArray(p) ? p[0] : p).join(''), html: parts.map(p => Array.isArray(p) ? p[1] : esc(p)).join('')});
  const a = (href, text) => href ? [text, `<a href="${esc(href)}"${/^https?:/.test(href) ? ' rel="noopener"' : ''}>${esc(text)}</a>`] : text;
  plain(`/-
${title}

The Lean version of the article: its ${report.definitions.length} definitions and the ${claims} claims that Leanify ${report.leanify}
reads from the LaTeX source (pin ${report.sourceHash}), as Lean states them, in the order of the
article. ${proved} of the ${claims} claims are proved; the axioms of the certificate are ${report.axioms.join(', ')}.

This file is a listing for reading: the statements are printed by Lean, and the proofs are
named, not repeated. The files that Lean checks are ${folder ? `in ${folder}` : 'those beside the article'}${sourceURL ? `\n(${sourceURL})` : ''}:
\`claimK\` below is \`${report.namespace}.claimK\` there, and \`Certified.lean\` proves all of them.
-/`, 'lv-c');
  const definitions = new Map(report.definitions.map((d, k) => [d.name, k]));
  const names = new Set(definitions.keys());
  const place = item => {
    if (!item.argument) return [item.entry];
    const p = item.argument;
    return [a(source && source + p.file + '#L' + p.line, `${p.file}, line ${p.line}`), ` (${p.name})`];
  };
  for (const section of sections) {
    plain('');
    const head = pieces('/-! ## ', a(section.label && reader + '#article-' + section.label.replace(/[^A-Za-z0-9]+/g, '-'), section.title), section.label ? ` (${section.label})` : '', ' -/');
    lines.push({text: head.text, html: `<span class="lv-h" id="lv-${section.id}">${head.html}</span>`});
    for (const item of section.items) {
      plain('');
      const line = a(reader + '#sentence-' + (item.sentence + 1), `line ${item.line}`);
      const doc = item.kind === 'definition' ? pieces(`/-- Definition ${item.index} (`, line, '). Well defined: ', ...place(item), ' -/')
        : pieces(`/-- Claim ${item.index}, ${item.role} (`, line, '): ',
            item.status === 'refuted' || item.status === 'unverified' ? [verified[item.status], `<span class="lv-${item.status}">${esc(verified[item.status])}</span>`] : verified[item.status],
            ...(item.premises.length ? [`, from claim${item.premises.length > 1 ? 's' : ''} `, ...item.premises.flatMap((k, n) => [...(n ? [', '] : []), a('#claim-' + k, String(k))])] : []),
            `. ${item.status === 'refuted' ? 'Refutation' : 'Proof'}: `, ...place(item), ' -/');
      lines.push({text: doc.text, html: `<span class="lv-c" id="${item.kind}-${item.index}">${doc.html}</span>`});
      const [first, ...body] = item.code.split('\n');
      const m = /^(theorem|def) (\S+)( :=?)$/.exec(first);
      lines.push({text: first, html: m ? `<span class="lv-k">${m[1]}</span> <span class="lv-n">${esc(m[2])}</span>${esc(m[3])}` : `<span class="lv-c">${esc(first)}</span>`});
      if (!body.length) continue;
      // the definitions of the article that a statement uses lead to them
      const own = item.kind === 'definition' ? item.name : null;
      const linked = linkDefinitions(body.join('\n'), names, name => name === own ? esc(name) : `<a class="lm-def" href="#definition-${definitions.get(name)}">${esc(name)}</a>`).split('\n');
      body.forEach((text, k) => lines.push({text, html: linked[k]}));
    }
  }
  return lines;
}

/** The Lean version as one text, in Lean's syntax, for reading and for download. `folder` is
    the folder of the article's Lean files as a reader finds it, `sourceURL` its address. */
export function leanText(report, sections, {title, folder = '', sourceURL = ''}) {
  return leanLines(report, sections, {title, folder, sourceURL}).map(l => l.text).join('\n') + '\n';
}

/**
 * The Lean version as a page beside the reader: the text of `leanText`, shown as the file
 * it is, with a number at every line (`#L12` is line 12). `reader` is the address of the
 * reader page, `download` that of the file, `sourceName` the article as a reader knows it
 * and `folder` the folder of its Lean files, `sourceURL` its address. With `leanSource`
 * (the address under which the Lean files are found, as for the reader) the place of a
 * proof links to its line. A line of a statement links to its sentence in the article, a
 * definition that a statement uses to its line here.
 */
export function renderLeanVersion(report, sections, {title, sourceName = 'the article', folder = '', sourceURL = '', assets, links = [], reader, home = '', leanSource: source = '', download}) {
  const n = (k, word) => `${k} ${word}${k === 1 ? '' : 's'}`;
  const lines = leanLines(report, sections, {title, folder, sourceURL, reader, source});
  const results = sections.filter(section => section.kind === 'result');
  const fileName = String(download ?? '').split(/[\\/]/).pop().replace(/[?#].*$/, '') || 'article.lean';
  const files = sourceURL || (source && folder ? source.replace('/blob/', '/tree/') + folder : '');
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} · Lean version · Leanify</title>
${assets.icon ? `<link rel="icon" href="${esc(assets.icon)}" type="image/svg+xml">` : ''}${assets.styles.map(href => `<link rel="stylesheet" href="${esc(href)}">`).join('')}</head>
<body class="lm-compiled lv-page lv-file-page"><a class="lm-skip" href="#lv-main">Skip to the Lean version</a>
<header class="lm-bar">${brandHTML(home)}<span class="lm-title">${esc(title)}: Lean version</span>
<nav class="lm-links">${links.map(l => `<a href="${esc(l.href)}">${esc(l.label)}</a>`).join('')}</nav></header>
<main id="lv-main" class="lv-main" tabindex="-1">
<div class="lv-file-head"><p class="lm-kicker">The article as Lean states it</p>
<p><code class="lv-file-name">${esc(fileName)}</code> <span class="lm-small">${n(lines.length, 'line')}, printed from the certificate of <code>${esc(sourceName)}</code> · <a href="${esc(download)}" download>Download</a>${files ? ` · <a href="${esc(files)}" rel="noopener">The files that Lean checks</a>` : ''}</span></p>
${results.length ? `<details class="lm-results"><summary>Results <span class="lm-count">${results.length}</span></summary><ul>${results.map(section => `<li><a href="#lv-${section.id}">${section.html ?? esc(section.title)}</a><span class="lm-small">${n(section.items.filter(item => item.kind === 'claim').length, 'claim')}</span></li>`).join('')}</ul></details>` : ''}</div>
<pre class="lv-file"><code>${lines.map((l, k) => `<span class="lv-l" id="L${k + 1}">${l.html}\n</span>`).join('')}</code></pre>
</main></body></html>`;
}
