import katex from 'katex';
import {parseArticle, renderArticle} from './article.mjs';

/* The single-text reader: the article is rendered from the very source the
   Lean kernel compiled, and every sentence carries the status that
   `#leanify_certify` recorded for it in `<article>.leanify.json`. Nothing in the
   reading column is written by hand; the inspector only shows data from the
   report (formal readings, Lean statements, premises). */

export const escape = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const standardAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const claimStatuses = new Set(['text', 'companion', 'quoted', 'unverified', 'refuted']);
const isVerified = status => status === 'text' || status === 'companion';

export const statusText = {
  text: 'Proved in Lean, step by step as in the article',
  companion: 'Proved in Lean, as read from the text',
  definition: 'Definition, well defined',
  notion: 'A quantity that the article uses and does not define',
  binder: 'Binds a variable',
  quoted: 'Quoted from the literature: assumed, not proved here',
  unverified: 'Compiled, not yet verified',
  refuted: 'False as stated: refuted in Lean',
  failed: 'Not compiled',
  prose: 'Prose, not compiled',
};

/** FNV-1a (64 bit) of the UTF-8 bytes with CRLF normalized, as `Leanify.sourcePin`. */
export function sourcePin(source) {
  let h = 0xcbf29ce484222325n;
  for (const b of new TextEncoder().encode(source.replace(/\r\n/g, '\n'))) h = ((h ^ BigInt(b)) * 0x100000001b3n) & 0xffffffffffffffffn;
  return 'fnv1a64:' + h.toString(16).padStart(16, '0');
}

export function validateReport(report, source) {
  if (!report || !Array.isArray(report.sentences) || !Array.isArray(report.claims) || !Array.isArray(report.definitions))
    throw new Error('Invalid Leanify report');
  if (report.sourceHash !== sourcePin(source))
    throw new Error('The article changed after its report was written: update the pin of #leanify_article and rebuild');
  // (beside the standard axioms: the statements the article quotes from the literature)
  const quotedAxiom = a => { const m = /\.Quoted\.claim(\d+)$/.exec(a); return !!m && report.claims[+m[1]]?.status === 'quoted'; };
  if (!Array.isArray(report.axioms) || report.axioms.some(a => !standardAxioms.has(a) && !quotedAxiom(a)))
    throw new Error('The certificate uses a nonstandard axiom');
  const length = [...source.replace(/\r\n/g, '\n')].length;
  report.sentences.forEach((s, i) => {
    if (s.index !== i || !Number.isSafeInteger(s.start) || !Number.isSafeInteger(s.stop) || s.start > s.stop || s.stop > length)
      throw new Error(`Invalid sentence ${i}`);
    if (!['prose', 'failed', 'compiled'].includes(s.outcome)) throw new Error(`Invalid outcome of sentence ${i}`);
  });
  report.claims.forEach((c, k) => {
    if (c.index !== k || !claimStatuses.has(c.status) || !report.sentences[c.sentence]) throw new Error(`Invalid claim ${k}`);
    if (c.premises.some(j => !report.claims[j])) throw new Error(`Claim ${k} has an unknown premise`);
    if (isVerified(c.status) && c.premises.some(j => !isVerified(report.claims[j].status) && report.claims[j].status !== 'quoted'))
      throw new Error(`Claim ${k} is verified from an unverified premise`);
    // (the sentences before it that are not read are earlier sentences without a reading)
    if ((c.after ?? []).some(t => !(t < c.sentence) || !report.sentences[t] || report.sentences[t].outcome === 'compiled'))
      throw new Error(`Claim ${k}: a sentence that it is said to follow unread is read, or is not before it`);
  });
  const verified = new Set(report.verified);
  report.claims.forEach(c => { if (isVerified(c.status) !== verified.has(c.index)) throw new Error(`Claim ${c.index}: status disagrees with the certificate`); });
  return report;
}

/** Status of a sentence, from the claims and definitions it compiled to. */
export function sentenceStatus(report, s) {
  if (s.outcome === 'failed') return 'failed';
  if (s.outcome === 'prose') return 'prose';
  const statuses = (s.claims ?? []).map(k => report.claims[k].status);
  if (statuses.includes('refuted')) return 'refuted';
  if (statuses.includes('unverified')) return 'unverified';
  if (statuses.includes('quoted')) return 'quoted';
  if (statuses.includes('companion')) return 'companion';
  if (statuses.includes('text')) return 'text';
  // `fix $b\in B$.`, `Let $w\in A$.`: no definition and no claim
  if (!(s.definitions ?? []).length && !(s.claims ?? []).length) return 'binder';
  // `Let $\chi(G)$ denote the chromatic number of a graph $G$.`: a quantity the article does not define
  if ((s.definitions ?? []).every(i => report.definitions[i]?.undefined)) return 'notion';
  return 'definition';
}

/** Sentences that get a marker: everything compiled or failed, and prose inside
    results and proofs (so that uncompiled mathematics stays visible). */
const marked = (report, s) => s.outcome !== 'prose' || s.environment !== 'text';

/**
 * A heading followed by its `\label` on the same line can leave the label's backslash as a
 * one-character sentence of the proof before it. It is no sentence: the report is read with
 * it as running text, which gets no marker (a marker would cut `\label` from its argument).
 */
export function withoutStrayLabels(report, source) {
  const points = [...source.replace(/\r\n/g, '\n')];
  const stray = s => s.outcome === 'prose' && s.environment !== 'text' && s.stop - s.start === 1 &&
    points[s.start] === '\\' && points.slice(s.start + 1, s.start + 7).join('') === 'label{';
  return report.sentences.some(stray)
    ? {...report, sentences: report.sentences.map(s => stray(s) ? {...s, environment: 'text'} : s)} : report;
}

// UTF-16 index of each code point offset (the report counts code points).
function utf16Index(source) {
  const map = [];
  let i = 0;
  for (const ch of source) { map.push(i); i += ch.length; }
  map.push(i);
  return cp => map[cp];
}

const displayEnvs = /^(?:equation|align|gather|multline|eqnarray|displaymath|math|flalign|alignat)\*?$/;

/** Formula regions [from, to) of the source, so markers never enter mathematics. */
export function mathRegions(src) {
  const out = [];
  let i = 0;
  while (i < src.length) {
    const c = src[i];
    if (c === '%' && src[i - 1] !== '\\') { const e = src.indexOf('\n', i); i = e < 0 ? src.length : e + 1; continue; }
    if (c === '\\' && (src[i + 1] === '$' || src[i + 1] === '\\')) { i += 2; continue; }
    let close = null, open = 0;
    if (src.startsWith('$$', i)) { close = '$$'; open = 2; }
    else if (c === '$') { close = '$'; open = 1; }
    else if (src.startsWith('\\(', i)) { close = '\\)'; open = 2; }
    else if (src.startsWith('\\[', i)) { close = '\\]'; open = 2; }
    else {
      const m = src.slice(i, i + 40).match(/^\\begin\{([A-Za-z*]+)\}/);
      if (m && displayEnvs.test(m[1])) { close = `\\end{${m[1]}}`; open = m[0].length; }
    }
    if (close) {
      const e = src.indexOf(close, i + open);
      const to = e < 0 ? src.length : e + close.length;
      out.push([i, to]);
      i = to;
      continue;
    }
    i++;
  }
  return out;
}

/** The source with private-use markers at the start and end of each marked sentence. */
export function markSentences(source, report) {
  const src = source.replace(/\r\n/g, '\n');
  const at = utf16Index(src);
  const regions = mathRegions(src);
  const outside = pos => {
    for (const [a, b] of regions) if (a < pos && pos < b) return b;
    return pos;
  };
  // a sentence ends one character into its last token; finish a control word it cut
  const wordEnd = pos => {
    const m = src.slice(Math.max(0, pos - 40), pos).match(/\\[A-Za-z]*$/);
    if (!m) return pos;
    const from = pos - m[0].length;
    if (m[0] === '\\') pos++;
    while (pos < src.length && /[A-Za-z]/.test(src[pos])) pos++;
    // the end of an environment (of a list that ends the sentence) is not cut either:
    // the sentence ends before it
    if (/^\\(?:begin|end)\{/.test(src.slice(from, pos + 1))) return from;
    return pos;
  };
  const inserts = [];
  for (const s of report.sentences) {
    if (!marked(report, s)) continue;
    const start = at(s.start), stop = outside(wordEnd(at(s.stop)));
    inserts.push([start, 0, `${s.index}`]);
    inserts.push([stop, 1, `${s.index}`]);
  }
  // later positions first; at equal positions, ends before starts
  inserts.sort((x, y) => y[0] - x[0] || x[1] - y[1]);
  let out = src;
  for (const [pos, , text] of inserts) out = out.slice(0, pos) + text + out.slice(pos);
  return out;
}

function renderFormula(tex) {
  // inline mode, so that long readings wrap after relations and operators
  // (a reading can leave a superscript without its argument, `\gamma^_{x}`: shown as an empty one)
  return katex.renderToString(String(tex).replace(/\^(?=_|\s|\)|$)/g, '^{}'), {displayMode: false, throwOnError: false, strict: 'ignore',
    macros: {'\\CC': '\\mathcal{C}'}, output: 'htmlAndMathml'});
}

// ---- a long reading, laid out in lines ----
// A reading is one formula, and a long one is not read as a run of text that breaks where the
// column ends. Its lines are its parts: the binders, each hypothesis (it ends with ⇒), each
// statement of a conjunction; a part inside another is indented. Nothing is added or left
// out: the lines, one after the other, are the reading.

const opens = new Set(['(', '[', '{', '\\{', '\\langle', '\\lfloor', '\\lceil', '\\lvert', '\\lVert', '\\begin']);
const closes = new Set([')', ']', '}', '\\}', '\\rangle', '\\rfloor', '\\rceil', '\\rvert', '\\rVert', '\\end']);
/** The tokens of a formula with the depth of the brackets around each; null if they do not match. */
function texTokens(tex) {
  const out = [];
  let depth = 0;
  for (const m of tex.matchAll(/\\[A-Za-z]+|\\[^A-Za-z]|[^\\]/gs)) {
    if (closes.has(m[0])) depth--;
    if (depth < 0) return null;
    out.push({text: m[0], at: m.index, depth});
    if (opens.has(m[0])) depth++;
  }
  return depth === 0 ? out : null;
}
/** About the number of characters that a formula prints. */
const printed = tex => tex.replace(/\\(?:text|operatorname|mathrm|mathbb|mathcal|mathbf|bigl|bigr|Bigl|Bigr|left|right)(?![A-Za-z])/g, '')
  .replace(/\\[A-Za-z]+/g, 'x').replace(/\\[^A-Za-z]/g, ' ').replace(/[{}^_]/g, '').replace(/\s+/g, ' ').trim().length;
const isBinder = t => t.text === '\\forall' || t.text === '\\exists';

/**
 * The lines of a reading, `{depth, tex}`. A reading that fits one line (`width` printed
 * characters, less its indentation) is that line. A reading that Leanify itself wrote in
 * lines (`\begin{array}{l}`, a conclusion of several equations) keeps them. A statement
 * that concludes a chain of hypotheses and begins with binders (`A ⇒ (∀y, B ⇒ (∀z, …))`)
 * goes on at the depth of the chain (`flat`): such a chain is a list, not a staircase.
 */
export function readingLines(tex, depth = 0, width = 52, flat = false) {
  tex = String(tex).trim();
  const one = [{depth, tex}];
  const array = /^\\begin\{array\}\{l\}(.*)\\end\{array\}$/s.exec(tex);
  if (array) {
    const tokens = texTokens(array[1]);
    if (!tokens) return one;
    const rows = [];
    let from = 0;
    for (const t of tokens) if (t.depth === 0 && t.text === '\\\\') { rows.push(array[1].slice(from, t.at)); from = t.at + 2; }
    rows.push(array[1].slice(from));
    return rows.flatMap(row => {
      const indent = /^\s*((?:\\quad\s*)*)/.exec(row);
      return readingLines(row.slice(indent[0].length), depth + (indent[1].match(/\\quad/g) ?? []).length, width);
    });
  }
  if (printed(tex) + 2 * depth <= width) return one;
  const tokens = texTokens(tex);
  if (!tokens) return one;
  const top = tokens.filter(t => t.depth === 0);
  const suffix = (lines, s) => lines.map((l, i) => i === lines.length - 1 ? {...l, tex: l.tex + s} : l);
  // the binders at the head: on lines of their own, and what they bind under them
  if (isBinder(top[0])) {
    const heads = [];
    let from = 0;
    for (;;) {
      if (!tex.slice(from).trimStart().startsWith('\\forall') && !tex.slice(from).trimStart().startsWith('\\exists')) break;
      const comma = top.find((t, i) => t.at >= from && t.text === ',' && (top[i + 1]?.text === '\\ ' || t.at === tex.trimEnd().length - 1));
      if (!comma) break;
      heads.push(tex.slice(from, comma.at + 1).trim());
      from = comma.at + (tex.startsWith('\\ ', comma.at + 1) ? 3 : 1);
    }
    if (!heads.length) return one;
    // (binders stand together on a line as long as they fit)
    const lines = [];
    for (const h of heads) {
      const last = lines.at(-1);
      if (last && printed(last.tex + h) + 2 * depth <= width) last.tex += '\\ ' + h;
      else lines.push({depth, tex: h});
    }
    const body = tex.slice(from).trim();
    return body ? [...lines, ...readingLines(body, flat ? depth : depth + 1, width)] : lines;
  }
  // a connective binds what stands before the first binder: a binder takes all that follows it
  const binder = top.find(isBinder)?.at ?? Infinity;
  for (const sep of ['\\Leftrightarrow', '\\Rightarrow', '\\lor', '\\land']) {
    const at = top.filter(t => t.text === sep && t.at < binder);
    if (!at.length) continue;
    const parts = at.map((t, i) => tex.slice(i ? at[i - 1].at + sep.length : 0, t.at)).concat(tex.slice(at.at(-1).at + sep.length));
    if (parts.slice(0, -1).some(p => !p.trim())) return one;
    // (at the end of a line ∧ and ∨ have nothing to their right: a space keeps them apart from the line)
    const end = sep === '\\land' || sep === '\\lor' ? '\\ ' + sep : sep;
    return parts.flatMap((p, i) => !p.trim() ? [] : i < parts.length - 1 ? suffix(readingLines(p, depth, width), end) : readingLines(p, depth, width, sep === '\\Rightarrow'));
  }
  // a statement in parentheses: they stay, around its lines
  if (tex.startsWith('(') && tex.endsWith(')') && tokens.slice(1, -1).every(t => t.depth > 0)) {
    const inner = readingLines(tex.slice(1, -1), depth, width, flat);
    if (inner.length > 1) return suffix(inner.map((l, i) => i ? l : {...l, tex: '(' + l.tex}), ')');
  }
  return one;
}

/** A reading as HTML: one formula, or a long one line by line (`readingLines`). */
export function renderReading(tex) {
  const lines = readingLines(tex);
  if (lines.length === 1 && lines[0].depth === 0) return renderFormula(lines[0].tex);
  return `<span class="lm-reading-lines">${lines.map(l => `<span class="lm-rl" style="--lm-d:${l.depth}">${renderFormula(l.tex)}</span>`).join('')}</span>`;
}

/** Operators written around their argument (`C^\top`, `\widehat C`) display with a placeholder. */
const symbolTex = s => s.startsWith('^') ? '(\\cdot)' + s : s === '\\widehat' ? '\\widehat{\\cdot}' : s;
/** The symbol of a definition, as the inspector and the Lean version show it. */
export const renderSymbol = symbol => renderFormula(symbolTex(symbol));

/** The name in the bar: with `home` (an address, or `{href, title}`) it leads back to a page of yours. */
export function brandHTML(home = '') {
  const to = typeof home === 'string' ? {href: home} : home ?? {};
  return to.href ? `<a class="lm-brand" href="${escape(to.href)}"${to.title ? ` title="${escape(to.title)}"` : ''}>Leanify</a>` : '<span class="lm-brand">Leanify</span>';
}

/** Inspector data for every marked sentence. */
export function inspectorData(report, {declarationURL = () => null} = {}) {
  const sentenceOfClaim = k => report.claims[k].sentence;
  const data = {};
  for (const s of report.sentences) {
    if (!marked(report, s)) continue;
    const status = sentenceStatus(report, s);
    data[s.index] = {
      status, label: statusText[status], line: s.line, environment: s.environment, message: s.message ?? null,
      claims: (s.claims ?? []).map(k => {
        const c = report.claims[k];
        return {index: k, role: c.role, status: c.status, statusText: statusText[c.status], note: c.note ?? '',
          step: c.step ?? '', hypotheses: c.hypotheses ?? '', rests: c.rests ?? [],
          // the sentences of its result or proof before it that are not read
          after: (c.after ?? []).map(t => ({sentence: t, line: report.sentences[t]?.line ?? 0})),
          reading: renderReading(c.reading), lean: c.lean, meaningful: c.meaningful,
          justification: c.justification, justificationURL: declarationURL(c.justification, c.module),
          premises: c.premises.map(j => ({claim: j, sentence: sentenceOfClaim(j), status: report.claims[j].status})),
          cites: c.cites, attribution: c.attribution ?? []};
      }),
      definitions: (s.definitions ?? []).map(i => {
        const d = report.definitions[i];
        return {index: i, name: d.name, symbol: renderSymbol(d.symbol || d.name),
          lean: d.lean, wellDefined: d.wellDefined, justification: d.justification,
          justificationURL: declarationURL(d.justification, d.module)};
      }),
    };
  }
  return data;
}

export function coverage(report) {
  const count = f => report.sentences.filter(f).length;
  const claims = st => report.claims.filter(c => c.status === st).length;
  return {
    sentences: report.sentences.length,
    compiled: count(s => s.outcome === 'compiled'),
    failed: count(s => s.outcome === 'failed'),
    proseMath: count(s => s.outcome === 'prose' && s.environment !== 'text'),
    claims: report.claims.length, text: claims('text'), companion: claims('companion'), unverified: claims('unverified'),
    quoted: claims('quoted'), resting: report.claims.filter(c => c.status !== 'quoted' && (c.rests ?? []).length).length,
    refuted: claims('refuted'),
    // the verified claims that follow a sentence of their result or proof that is not read
    after: report.claims.filter(c => (c.status === 'text' || c.status === 'companion') && (c.after ?? []).length).length,
    definitions: report.definitions.length,
  };
}

/**
 * The source with an article's own marking macros blanked, for display: a macro of
 * `wrappers` keeps its argument (`\rev{…}`, the colour of a revision), a macro of `dropped`
 * goes with its argument (`\moved{…}`, a margin note), and a macro of `switches` goes
 * (`\revon`). Every character keeps its place, so the positions of the report's sentences
 * still point at their text. A wrapper may span paragraphs and displays, which the reader
 * does not render as the argument of a command.
 */
export function blankMarks(source, {wrappers = [], dropped = [], switches = []} = {}) {
  if (!wrappers.length && !dropped.length && !switches.length) return source;
  const out = [...source];
  const blank = (from, to) => { for (let i = from; i < to; i++) if (out[i] !== '\n') out[i] = ' '; };
  const close = open => {
    let depth = 0;
    for (let i = open; i < source.length; i++) {
      if (source[i] === '\\') { i++; continue; }
      if (source[i] === '{') depth++;
      else if (source[i] === '}' && --depth === 0) return i;
    }
    return -1;
  };
  const name = list => list.map(n => n.replace(/[^A-Za-z]/g, '')).filter(Boolean).join('|');
  if (wrappers.length || dropped.length)
    for (const m of source.matchAll(new RegExp(`\\\\(${name([...wrappers, ...dropped])})\\{`, 'g'))) {
      // (not where the macro itself is defined)
      if (/\\(?:re)?newcommand\{?$/.test(source.slice(Math.max(0, m.index - 14), m.index))) continue;
      const open = m.index + m[0].length - 1, end = close(open);
      if (end < 0) continue;
      if (wrappers.includes(m[1])) { blank(m.index, open + 1); blank(end, end + 1); }
      else blank(m.index, end + 1);
    }
  if (switches.length)
    for (const m of source.matchAll(new RegExp(`\\\\(?:${name(switches)})(?![A-Za-z])`, 'g'))) blank(m.index, m.index + m[0].length);
  return out.join('');
}

/** The reading column: the compiled source, with sentence markers. */
export function renderCompiledArticle({source, bibliography = '', report, config = {}, figureURL = x => x, sourceDate = ''}) {
  validateReport(report, source);
  report = withoutStrayLabels(report, source);
  // (the report is of the source as it is; what is shown has the article's marking macros blanked)
  const shown = blankMarks(source, config.marks);
  const article = parseArticle(markSentences(shown, report), bibliography, {referenceChoices: config.referenceChoices ?? {}});
  // (the article begins with its title: the files of the article are on the page of the guide)
  let html = renderArticle(article, {definitions: config.definitions ?? {}, figureURL, sourceURL: '', sourceDate, verificationAnchor: '',
    pageReferences: config.pageReferences ?? {}});
  // markers never belong inside attributes (titles, contents links)
  html = html.replace(/="([^"]*)"/g, (m, v) => /[-]/.test(v) ? `="${v.replace(/\d+|\d+/g, '')}"` : m);
  const statusOf = k => sentenceStatus(report, report.sentences[k]);
  html = html.replace(/(\d+)/g, (_, k) => {
    const st = statusOf(Number(k));
    return `<button type="button" class="lm-dot lm-${st}" data-sentence="${k}" aria-label="Sentence ${Number(k) + 1}: ${escape(statusText[st])}"></button>`;
  });
  html = html.replace(/(\d+)/g, (_, k) => `<span class="lm-end" data-sentence="${k}"></span>`);
  // a paragraph that holds only markers (beside a display) needs no box of its own
  html = html.replace(/<div class="article-paragraph"[^>]*><p>((?:\s|<button type="button" class="lm-dot[^>]*><\/button>|<span class="lm-end"[^>]*><\/span>)*)<\/p><\/div>/g, '$1');
  if (/[-]/.test(html)) throw new Error('A sentence marker was not placed');
  return html;
}

/** The name of the page with the files of the article and the guide to checking the
    certificate, as the pages link it. */
export const guideName = 'Source files and verification';
/** Where Leanify is explained, for the reader who meets it on a page. */
export const leanifyURL = 'https://corrram.github.io/leanify/';
export const leanifyLink = {href: leanifyURL, label: 'What is Leanify?'};

/** How to read the page, for the box of the overview, when the caller does not say it:
    `sourceName` is the file as a reader knows it, `guide` the address of the page with the
    files and the guide to checking the certificate. */
export function introText({sourceName = 'the article', guide = ''} = {}) {
  return `This page renders <code>${escape(sourceName)}</code>, the text that Lean compiles. ` +
    'A marker at the start of a sentence shows what Lean checked for it: select it to see the statement as Leanify reads it, and its Lean proof. ' +
    '<span class="lm-dot lm-companion" aria-hidden="true"></span> A blue sentence is proved in Lean as Leanify reads it; the Lean proof need not follow the printed one. ' +
    '<span class="lm-dot lm-text" aria-hidden="true"></span> A green sentence is proved step by step as in the article: Lean derives it from exactly the earlier statements that the sentence refers to, which are proved themselves. ' +
    'Both are proved completely. ' +
    'Every theorem, lemma, proposition and corollary has a <strong>Lean</strong> button beside its heading, for its statement and its proof. ' +
    'A box of the list above shows or hides the markers of its kind, and its arrows go to the sentence of that kind before and after the one shown.' +
    (guide ? ` The files of the article, and how to have Lean check all of this on your own machine: <a href="${escape(guide)}">${guideName}</a>.` : '');
}

/** What a status that is still open is called in the bar and in the overview. */
const openText = {refuted: 'false as stated', failed: 'not compiled', unverified: 'not verified'};

/** The environments whose every sentence is a statement: one that is not read leaves the result partly read. */
const statementEnvs = new Set(['theorem', 'lemma', 'proposition', 'corollary', 'definition']);

/**
 * The two levels of a certificate. First the results: an environment that states a claim
 * (a theorem, and an example or a remark that asserts something) is *verified* when every
 * claim of it is proved in Lean and, for a theorem, lemma, proposition or corollary, every
 * sentence of the statement is read. Then the printed proofs: a proof is *derived* when
 * its result is proved from the steps of the proof, sentence by sentence. `unread` counts
 * the sentences that are not compiled by where they are: `statements` (in a theorem or a
 * definition, where one puts the result in question) and `elsewhere` (proofs, examples and
 * the running text, where it leaves the results as they are).
 */
export function levels(report) {
  const proved = c => c.status === 'text' || c.status === 'companion';
  const results = new Map();
  for (const s of report.sentences) {
    if (s.environment === 'text' || s.environment === 'proof') continue;
    const r = results.get(s.env) ?? {environment: s.environment, claims: [], failed: 0};
    r.claims.push(...(s.claims ?? []).map(k => report.claims[k]));
    if (s.outcome === 'failed') r.failed++;
    results.set(s.env, r);
  }
  const stated = [...results.values()].filter(r => r.claims.length);
  const verified = stated.filter(r => r.claims.every(proved) && !(statementEnvs.has(r.environment) && r.failed));
  const proofs = new Set(report.sentences.filter(s => s.environment === 'proof').map(s => s.env));
  const derived = new Set(report.claims.filter(c => c.role === 'statement' && c.premises.length && proved(c))
    .map(c => report.sentences[c.sentence].env));
  const failed = report.sentences.filter(s => s.outcome === 'failed');
  const statements = failed.filter(s => statementEnvs.has(s.environment)).length;
  return {results: stated.length, verified: verified.length, proofs: proofs.size, derived: derived.size,
    unread: {statements, elsewhere: failed.length - statements}};
}

/**
 * A complete reader page. `assets` gives the stylesheet and script URLs.
 *
 * The article fills the reading column from its first line. What Lean checked is beside it:
 * the overview (the verdict, the sentences that are still open, the kinds of markers), and
 * in its place the inspector of the sentence or result that a reader selects. The bar keeps
 * to what a reader comes for: `links` (`{href, label}`), by default one link to the page with
 * the files and the guide, and a button for every status that is still open (false as
 * stated, not compiled, not verified), which goes to the next sentence of that status.
 * `home` (an address, or `{href, title}`) makes the name in the bar the way back to a page of
 * yours. `leanSource` is the address under which the Lean files of the proofs are found
 * (`https://github.com/…/blob/<commit>/`): the place of a proof then links to its line.
 * `intro` replaces the text of the box "How to read this page" (`introText`, from
 * `sourceName` and `guide`).
 */
export function renderCompiledReader({title, source, bibliography, report, config, figureURL, sourceDate,
    assets, links = [], declarationURL, home = '', leanSource = '', sourceName, guide = '', intro = introText({sourceName, guide}), built = {}}) {
  report = withoutStrayLabels(report, source);
  const body = renderCompiledArticle({source, bibliography, report, config, figureURL, sourceDate});
  const site = JSON.stringify({source: leanSource}).replaceAll('<', '\\u003c');
  const brand = brandHTML(home);
  const data = JSON.stringify(inspectorData(report, {declarationURL})).replaceAll('<', '\\u003c');
  const c = coverage(report);
  const n = (k, word) => `${k} ${word}${k === 1 ? '' : 's'}`;
  const jump = k => `<button type="button" class="lm-jump" data-sentence="${k}"><span class="lm-dot lm-${sentenceStatus(report, report.sentences[k])}" aria-hidden="true"></span>${escape(report.sentences[k].environment)} · line ${report.sentences[k].line}</button>`;
  // results closed by a compiled proof: their first statement sentence
  const proved = [...new Map(report.claims.filter(cl => cl.role === 'statement' && cl.premises.length)
    .map(cl => [report.sentences[cl.sentence].env, cl.sentence])).values()].map(jump);
  // one box per status that occurs, with the number of its markers, under a box
  // that shows or hides them all (a status without markers would filter nothing)
  const counts = new Map(), marks = new Map();
  for (const s of report.sentences) if (marked(report, s)) {
    const st = sentenceStatus(report, s);
    counts.set(st, (counts.get(st) ?? 0) + 1);
    marks.set(st, [...marks.get(st) ?? [], s.index]);
  }
  const total = [...counts.values()].reduce((a, b) => a + b, 0);
  // (what is still open first; each with the way to the sentence before and after: a status
  // with few sentences is found at once)
  const legend = `<legend><label class="lm-filter lm-filter-all"><input type="checkbox" data-filter-all checked>All markers</label> <span class="lm-count">${total}</span></legend>` +
    ['refuted', 'failed', 'unverified', 'quoted', 'text', 'companion', 'definition', 'notion', 'binder', 'prose'].filter(st => counts.has(st)).map(st =>
    `<div class="lm-status"><label class="lm-filter"><input type="checkbox" data-filter="${st}" checked><span class="lm-dot lm-${st}" aria-hidden="true"></span>${escape(statusText[st])}</label><span class="lm-count">${counts.get(st)}</span>` +
    `<span class="lm-steps"><button type="button" class="lm-go" data-step="${st}" data-dir="-1" aria-label="Previous sentence: ${escape(statusText[st])}">‹</button><button type="button" class="lm-go" data-step="${st}" data-dir="1" aria-label="Next sentence: ${escape(statusText[st])}">›</button></span></div>`).join('');
  // The sentences that are still open, at hand wherever the reader is: a button of the bar
  // for each status goes to the next one, and the overview lists them.
  const openStatuses = Object.keys(openText).filter(st => counts.has(st));
  // (a sentence that is not read in a proof, an example or the running text leaves every
  // result as it is: the bar notes it, and keeps the alert for one inside a statement)
  const lv = levels(report);
  const quiet = st => st === 'failed' && !lv.unread.statements;
  const alerts = openStatuses.map(st => `<button type="button" class="lm-alert lm-${st}${quiet(st) ? ' lm-quiet' : ''}" data-step="${st}" data-dir="1" title="Go to the next sentence: ${escape(statusText[st])}"><span class="lm-dot lm-${st}" aria-hidden="true"></span>${counts.get(st)} ${quiet(st) ? `sentence${counts.get(st) === 1 ? '' : 's'} not read` : openText[st]}<span aria-hidden="true"> ›</span></button>`).join('');
  const allVerified = lv.results > 0 && lv.verified === lv.results;
  const resultsPill = lv.results ? `<a class="lm-results${allVerified ? ' lm-results-verified' : ''}" href="#lm-summary" title="A result is verified when every claim of its statement is proved in Lean">${lv.verified} of ${lv.results} result${lv.results === 1 ? '' : 's'} verified</a>` : '';
  const where = lv.unread.statements ? `${n(lv.unread.statements, 'sentence')} of a statement or definition ${lv.unread.statements === 1 ? 'is' : 'are'} not read` : '';
  const levelLines = lv.results ? `<ul class="lm-levels"><li><strong>Results:</strong> ${lv.verified} of ${lv.results} verified${where ? ` (${where})` : ''}. Every claim of a verified result is proved in Lean.</li>` +
    (lv.proofs ? `<li><strong>Printed proofs:</strong> ${lv.derived} of ${lv.proofs} derived sentence by sentence${lv.unread.elsewhere ? `; ${n(lv.unread.elsewhere, 'sentence')} of the proofs, examples and running text ${lv.unread.elsewhere === 1 ? 'is' : 'are'} not read` : ''}. A verified result can have a separate Lean proof even when the printed steps remain unchecked.</li>` : '') + '</ul>' : '';
  const most = 12;
  const openList = openStatuses.map(st => `<p class="lm-open-list"><strong>${openText[st].replace(/^./, ch => ch.toUpperCase())}:</strong> ${marks.get(st).slice(0, most).map(jump).join(' ')}${marks.get(st).length > most ? ` and ${marks.get(st).length - most} more` : ''}</p>`).join('');
  // the verdict in one sentence, then what is still open, then the numbers behind it
  const proven = c.text + c.companion;
  const are = k => k === 1 ? 'is' : 'are';
  const verdict = !c.claims ? 'Leanify reads no claim in this article.'
    : proven === c.claims ? `${c.claims === 1 ? 'The one claim' : `All ${c.claims} claims`} that Leanify reads in this article ${are(c.claims)} proved in Lean.`
    : `${proven} of the ${c.claims} claims that Leanify reads in this article ${are(proven)} proved in Lean.`;
  const open = [c.refuted && `<strong>${c.refuted} ${are(c.refuted)} false as stated</strong>`,
    c.quoted && `${c.quoted} ${are(c.quoted)} quoted from the literature and assumed (${c.resting} of the proved claims rest on ${c.quoted === 1 ? 'it' : 'them'})`,
    c.unverified && `${c.unverified} ${are(c.unverified)} not verified yet`].filter(Boolean);
  const numbers = `${n(c.claims, 'claim')} and ${n(c.definitions, 'definition')}, read from ${c.compiled} of the ${n(c.sentences, 'sentence')}. ` +
    (c.failed ? `${n(c.failed, 'sentence')} ${c.failed === 1 ? 'is' : 'are'} not read. ` : '') +
    (c.proseMath ? `${n(c.proseMath, 'sentence')} of the results and proofs ${are(c.proseMath)} prose that Leanify does not read yet.` : '');
  // What the page was made from, so that it can be tied to the files that Lean checks:
  // the Leanify and the Lean that certified, the commit of the repository and its day.
  const short = rev => escape(String(rev).slice(0, 7));
  const day = /^\d{4}-\d{2}-\d{2}$/.test(built.date ?? '') ? new Date(built.date + 'T00:00:00Z').toLocaleDateString('en-GB', {day: 'numeric', month: 'long', year: 'numeric', timeZone: 'UTC'}) : '';
  const commitShown = built.commit ? `commit ${built.repository ? `<a href="${escape(built.repository)}/tree/${escape(built.commit)}"><code>${short(built.commit)}</code></a>` : `<code>${short(built.commit)}</code>`}${day ? ` of ${day}` : ''}` : '';
  const stampLine = [
    `Certified with <a href="${leanifyURL}">Leanify</a> ${escape(report.leanify ?? '')}${built.leanifyRevision ? ` (<code>${short(built.leanifyRevision)}</code>)` : ''}${built.toolchain ? ` and Lean ${escape(built.toolchain.replace(/^.*:/, ''))}` : ''}.`,
    commitShown ? `This page is made from ${commitShown}.${guide ? ` The commands to check it are under <a href="${escape(guide)}">${guideName}</a>.` : ''}` : '',
    report.sourceHash ? `Pin of the article’s text: <code>${escape(report.sourceHash)}</code>.` : '',
  ].filter(Boolean).join(' ');
  // (a marker is a sentence, and a sentence can hold several claims or definitions)
  const perSentence = c.claims + c.definitions > (counts.get('text') ?? 0) + (counts.get('companion') ?? 0) + (counts.get('definition') ?? 0)
    ? '<p class="lm-small lm-per-sentence">The list counts sentences, one marker each. A sentence can state several claims or definitions, so it has fewer entries than there are claims and definitions.</p>' : '';
  const details = [
    c.text && c.companion ? `Of the ${proven} proved claims, ${c.text} ${are(c.text)} proved step by step as in the article and ${c.companion} by a Lean proof of ${c.companion === 1 ? 'its' : 'their'} own.` : '',
    c.after ? `${c.after} of the proved claims ${c.after === 1 ? 'follows' : 'follow'} a sentence of ${c.after === 1 ? 'its' : 'their'} result or proof that is not read, and ${are(c.after)} proved as read.` : '',
  ].filter(Boolean).join(' ');
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${escape(title)} · Leanify</title>
${assets.icon ? `<link rel="icon" href="${escape(assets.icon)}" type="image/svg+xml">` : ''}${assets.styles.map(href => `<link rel="stylesheet" href="${escape(href)}">`).join('')}
${assets.proofs ? `<script defer src="${escape(assets.proofs)}"></script>` : ''}<script defer src="${escape(assets.script)}"></script></head>
<body class="lm-compiled"><a class="lm-skip" href="#lm-article">Skip to article</a>
<header class="lm-bar">${brand}<span class="lm-title">${escape(title)}</span>${resultsPill}${alerts ? `<span class="lm-alerts">${alerts}</span>` : ''}
<nav class="lm-links">${links.map(l => `<a href="${escape(l.href)}">${escape(l.label)}</a>`).join('')}</nav></header>
<div class="lm-layout"><main id="lm-article" tabindex="-1">
${body}</main>
<aside class="lm-side" aria-label="What Lean checked">
<section class="lm-overview" id="lm-summary"><details class="lm-evidence" open><summary>Verification · ${lv.verified}/${lv.results} results${lv.proofs ? ` · ${lv.derived}/${lv.proofs} printed proofs` : ''}</summary>
<p class="lm-kicker">Single source · compiled by the Lean kernel</p>
<p class="lm-verdict${c.refuted ? ' lm-verdict-refuted' : proven === c.claims && c.claims ? ' lm-verdict-proved' : ''}"><strong>${verdict}</strong>${open.length ? ` ${open.join(', ').replace(/^./, ch => ch.toUpperCase())}.` : ''}</p>
${levelLines}<p class="lm-small lm-what"><a href="${leanifyURL}">Leanify</a> compiles the LaTeX source of an article to Lean statements, and Lean checks the proofs supplied for them. <a href="${leanifyURL}">What is Leanify?</a></p>
<p class="lm-small lm-numbers">${numbers}</p>
${openList}<fieldset class="lm-legend">${legend}</fieldset>
${perSentence}<p class="lm-small lm-hint">Select a marker <span class="lm-dot lm-companion" aria-hidden="true"></span> at the start of a sentence to see what Lean checked for it, or the <strong>Lean</strong> button of a result for its statement and proof.</p>
${proved.length ? `<p class="lm-proved">Results whose proof is compiled sentence by sentence: ${proved.join(' · ')}</p>` : ''}
<details class="lm-about"><summary>How to read this page</summary><p>${intro}</p>${details ? `<p>${details}</p>` : ''}</details>
<p class="lm-small lm-stamp">${stampLine}</p></details></section>
<div class="lm-inspector" aria-label="Sentence inspector" aria-live="polite" hidden></div></aside></div>
<script id="lm-site" type="application/json">${site}</script><script id="lm-data" type="application/json">${data}</script></body></html>`;
}
