import {readFileSync} from 'node:fs';
import test from 'node:test';
import assert from 'node:assert/strict';
import {sourcePin, mathRegions, markSentences, sentenceStatus, validateReport, renderCompiledArticle, renderCompiledReader, inspectorData, coverage, levels, readingLines, renderReading} from '../reader/reader.mjs';

const source = String.raw`\title{A compiled note}
\author{A mathematician}
\begin{document}
\maketitle
\section{Squares}
For a real number $x$, let $q(x)\coloneqq x^2$.
\begin{theorem}\label{thm:q}
Every real number $x$ satisfies $q(x)\ge0$.
\end{theorem}
\begin{proof}
Squares are nonnegative, so
\[ q(x)\ge0. \]
\end{proof}
\leavevmode
\end{document}`;

const cp = s => [...s];
const at = (needle, from = 0) => cp(source).join('').indexOf(needle, from);

function report() {
  const s1 = at('For a real'), e1 = at('x^2$.') + 5;
  const s2 = at('Every real'), e2 = at('ge0$.') + 5;
  const s3 = at('Squares are'), e3 = at('ge0. \\]') + 4; // ends inside the display
  const s4 = at('\\leavevmode');
  const sentence = (index, start, stop, environment, extra) => ({index, start, stop, line: 1, column: 1, environment, env: 0, label: '', ...extra});
  return {
    article: 'note.tex', sourceHash: sourcePin(source), verified: [0, 1], axioms: ['propext', 'Quot.sound'],
    definitions: [{index: 0, name: 'q', symbol: 'q', key: 'q', sentence: 0, lean: 'fun x => x ^ 2', wellDefined: 'True', justification: 'J.defined0', module: 'M'}],
    claims: [
      {index: 0, sentence: 1, role: 'statement', cites: [], premises: [1], status: 'text', rank: 1, reading: '\\forall x, q(x)\\ge 0', lean: '∀ x, 0 ≤ q x', meaningful: 'True', justification: 'J.proof0', module: 'M'},
      {index: 1, sentence: 2, role: 'proof step', cites: [], premises: [], status: 'text', rank: 0, reading: 'q(x)\\ge0', lean: '0 ≤ q x', meaningful: 'True', justification: 'J.proof1', module: 'M'},
    ],
    sentences: [
      sentence(0, s1, e1, 'text', {outcome: 'compiled', definitions: [0], claims: []}),
      sentence(1, s2, e2, 'theorem', {outcome: 'compiled', definitions: [], claims: [0]}),
      sentence(2, s3, e3, 'proof', {outcome: 'compiled', definitions: [], claims: [1]}),
      sentence(3, s4, s4 + 1, 'proof', {outcome: 'prose'}),
    ],
  };
}

test('the source pin is FNV-1a over UTF-8 with CRLF normalized', () => {
  assert.equal(sourcePin(''), 'fnv1a64:cbf29ce484222325');
  assert.equal(sourcePin('a\r\nb'), sourcePin('a\nb'));
  assert.notEqual(sourcePin('a'), sourcePin('b'));
});

test('markers stay outside formulas and control words', () => {
  const r = report();
  assert.deepEqual(mathRegions('a $x$ b \\[y\\] c').map(([a, b]) => b - a), [3, 5]);
  const marked = markSentences(source, r);
  // the end of sentence 2 moves past the display that contains its period
  assert.match(marked, /ge0\. \\\]2/);
  // a sentence that ends one character into \leavevmode keeps the command whole
  assert.match(marked, /\\leavevmode3/);
  for (const [a, b] of mathRegions(marked)) assert.doesNotMatch(marked.slice(a, b), /[-]/);
});

test('sentence status follows the certificate', () => {
  const r = report();
  assert.equal(sentenceStatus(r, r.sentences[0]), 'definition');
  assert.equal(sentenceStatus(r, r.sentences[1]), 'text');
  assert.equal(sentenceStatus(r, r.sentences[3]), 'prose');
  const data = inspectorData(r);
  assert.equal(data[1].claims[0].premises[0].sentence, 2);
  assert.equal(data[0].definitions[0].name, 'q');
});

test('the reader renders the compiled source with one marker per sentence', () => {
  const html = renderCompiledArticle({source, report: report()});
  for (const k of [0, 1, 2, 3]) assert.match(html, new RegExp(`class="lm-dot lm-\\w+" data-sentence="${k}"`));
  assert.equal((html.match(/class="lm-end"/g) ?? []).length, 4);
  assert.doesNotMatch(html, /[-]/);
});

test('stale or inconsistent reports are rejected', () => {
  assert.throws(() => validateReport(report(), source + ' '), /changed after its report/);
  const r = report();
  r.axioms.push('sorryAx');
  assert.throws(() => validateReport(r, source), /nonstandard axiom/);
  const u = report();
  u.claims[1].status = 'unverified';
  u.verified = [0];
  assert.throws(() => validateReport(u, source), /unverified premise/);
});

test('a refuted claim is marked false, and claims resting on it are not verified', () => {
  const r = report();
  r.claims[1].status = 'refuted';
  r.claims[1].justification = 'J.refute1';
  r.claims[0].status = 'unverified';
  r.claims[0].note = 'it rests on claim 1, which is refuted';
  r.verified = [];
  validateReport(r, source);
  assert.equal(sentenceStatus(r, r.sentences[2]), 'refuted');
  assert.equal(sentenceStatus(r, r.sentences[1]), 'unverified');
  const data = inspectorData(r);
  assert.equal(data[1].claims[0].note, 'it rests on claim 1, which is refuted');
  // a refuted claim never counts as verified
  const v = report();
  v.claims[1].status = 'refuted';
  assert.throws(() => validateReport(v, source), /unverified premise|disagrees/);
});

test('what is still open is at hand: a button of the bar for each status, a list in the overview, first in the legend', () => {
  const r = report();
  r.claims[1].status = 'refuted';
  r.claims[1].justification = 'J.refute1';
  r.claims[0].status = 'unverified';
  r.claims[0].note = 'it rests on claim 1, which is refuted';
  r.verified = [];
  const html = renderCompiledReader({title: 'Note', source, report: r, assets: {styles: [], script: 'reader.js'}});
  const bar = html.match(/<header class="lm-bar">.*?<\/header>/s)[0];
  assert.deepEqual([...bar.matchAll(/<button type="button" class="lm-alert lm-(\w+)" data-step="\1" data-dir="1"[^>]*>.*?<\/span>(\d+) ([a-z ]+)</g)].map(m => [m[1], Number(m[2]), m[3]]),
    [['refuted', 1, 'false as stated'], ['unverified', 1, 'not verified']]);
  const overview = html.match(/<section class="lm-overview".*?<\/section>/s)[0];
  assert.match(overview, /<p class="lm-open-list"><strong>False as stated:<\/strong> <button type="button" class="lm-jump" data-sentence="2">/);
  assert.match(overview, /<p class="lm-open-list"><strong>Not verified:<\/strong> <button type="button" class="lm-jump" data-sentence="1">/);
  assert.deepEqual([...overview.matchAll(/data-filter="(\w+)"/g)].map(m => m[1]).slice(0, 2), ['refuted', 'unverified']);
});

test('a long reading is laid out in lines, and the lines are the reading', () => {
  const lines = tex => readingLines(tex).map(l => '  '.repeat(l.depth) + l.tex);
  // a short one is one formula, as before
  assert.deepEqual(lines('\\forall x\\in \\mathbb{R},\\ 0\\le {x}^{2}'), ['\\forall x\\in \\mathbb{R},\\ 0\\le {x}^{2}']);
  assert(!renderReading('\\forall x\\in \\mathbb{R},\\ 0\\le {x}^{2}').includes('lm-rl'));
  // binders, then each hypothesis, then each statement of the conclusion; a chain of hypotheses is a list
  const long = '\\forall x\\in [0,1]\\to [0,1]\\to \\mathbb{R},\\ \\mathcal{C}(x)\\Rightarrow (\\forall y\\in ([0,1]\\to [0,1]\\to \\mathrm{Prop})\\to \\mathbb{R},\\ ' +
    '(\\forall s\\in [0,1]\\to [0,1]\\to \\mathrm{Prop},\\ y(s)=\\operatorname{coupling}(x)(s))\\Rightarrow \\rho(x)=12\\,\\mathbb{E}_{y}\\bigl[(z\\in [0,1]\\mapsto (s\\in [0,1]\\mapsto z\\,s))\\bigr]-3\\land ' +
    '\\nu(x)=12\\,\\mathbb{E}_{y}\\bigl[(z\\in [0,1]\\mapsto (s\\in [0,1]\\mapsto {z}^{2}\\,s))\\bigr]-2)';
  assert.deepEqual(lines(long), [
    '\\forall x\\in [0,1]\\to [0,1]\\to \\mathbb{R},',
    '  \\mathcal{C}(x)\\Rightarrow',
    '  (\\forall y\\in ([0,1]\\to [0,1]\\to \\mathrm{Prop})\\to \\mathbb{R},',
    '  (\\forall s\\in [0,1]\\to [0,1]\\to \\mathrm{Prop},\\ y(s)=\\operatorname{coupling}(x)(s))\\Rightarrow',
    '  \\rho(x)=12\\,\\mathbb{E}_{y}\\bigl[(z\\in [0,1]\\mapsto (s\\in [0,1]\\mapsto z\\,s))\\bigr]-3\\ \\land',
    '  \\nu(x)=12\\,\\mathbb{E}_{y}\\bigl[(z\\in [0,1]\\mapsto (s\\in [0,1]\\mapsto {z}^{2}\\,s))\\bigr]-2)']);
  // nothing is added and nothing left out
  const plain = t => t.replace(/\\ /g, '').replace(/\s+/g, '');
  assert.equal(plain(readingLines(long).map(l => l.tex).join('')), plain(long));
  assert.equal(renderReading(long).match(/<span class="lm-rl" style="--lm-d:(\d)">/g).length, 6);
  // a connective after a binder belongs to what the binder binds: the line is not cut there
  const scoped = '\\operatorname{Continuous}(f)\\land \\operatorname{Bounded}(f)\\Rightarrow \\forall x\\in \\mathbb{R}\\text{ with }0<x,\\ \\exists y\\in \\mathbb{R},\\ f(y)=x\\land 0<y\\land y<x+1\\land f(x)<f(y)+1';
  assert.deepEqual(lines(scoped), [
    '\\operatorname{Continuous}(f)\\land \\operatorname{Bounded}(f)\\Rightarrow',
    '\\forall x\\in \\mathbb{R}\\text{ with }0<x,\\ \\exists y\\in \\mathbb{R},',
    'f(y)=x\\land 0<y\\land y<x+1\\land f(x)<f(y)+1']);
  // the lines that Leanify writes itself (a conclusion of several equations) are kept
  assert.deepEqual(lines('\\begin{array}{l}\\forall x\\in \\mathbb{R}\\text{ with }0<x,\\\\\\quad f(x)-2=x+\\frac{1}{x}-2\\land\\\\\\quad x+\\frac{1}{x}-2=\\frac{{x}^{2}-2\\,x+1}{x}\\end{array}'),
    ['\\forall x\\in \\mathbb{R}\\text{ with }0<x,', '  f(x)-2=x+\\frac{1}{x}-2\\land', '  x+\\frac{1}{x}-2=\\frac{{x}^{2}-2\\,x+1}{x}']);
  // brackets that do not match: the reading stays as it is
  assert.deepEqual(lines('\\forall x\\in (0,1,\\ ' + 'x<1\\land '.repeat(12) + 'x<2'), ['\\forall x\\in (0,1,\\ ' + 'x<1\\land '.repeat(12) + 'x<2']);
});

test('the legend has a box per status that occurs, with its count, under one for all of them', () => {
  const html = renderCompiledReader({title: 'Note', source, report: report(), assets: {styles: [], script: 'reader.js'}});
  const legend = html.match(/<fieldset class="lm-legend">.*?<\/fieldset>/s)[0];
  assert.match(legend, /^<fieldset class="lm-legend"><legend><label class="lm-filter lm-filter-all"><input type="checkbox" data-filter-all checked>All markers<\/label> <span class="lm-count">4<\/span><\/legend>/);
  // each status has the way to its sentence before and after
  assert.match(legend, /<button type="button" class="lm-go" data-step="text" data-dir="-1" aria-label="Previous sentence: Proved in Lean, step by step as in the article">‹<\/button><button type="button" class="lm-go" data-step="text" data-dir="1"/);
  assert.deepEqual([...legend.matchAll(/data-filter="(\w+)".*?lm-count">(\d+)</g)].map(m => [m[1], Number(m[2])]),
    [['text', 2], ['definition', 1], ['prose', 1]]);
});

test('a verified claim after a sentence that is not read says so', () => {
  const r = report();
  r.sentences[0] = {...r.sentences[0], outcome: 'prose', definitions: [], claims: []};
  r.claims[0].after = [0];
  validateReport(r, source);
  // a sentence that is read, or one after the claim, is refused
  const bad = report();
  bad.claims[1].after = [1];
  assert.throws(() => validateReport(bad, source), /follow unread/);
  assert.deepEqual(inspectorData(r)[1].claims[0].after, [{sentence: 0, line: r.sentences[0].line}]);
  assert.equal(coverage(r).after, 1);
  const html = renderCompiledReader({title: 'Note', source, report: r, assets: {styles: [], script: 'reader.js'}});
  assert.match(html, /1 of the proved claims follows a sentence of its result or proof that is not read, and is proved as read\./);
  assert.doesNotMatch(renderCompiledReader({title: 'Note', source, report: report(), assets: {styles: [], script: 'reader.js'}}), /proved as read/);
});

test('a statement quoted from the literature is an assumption, and a verified claim may rest on it', () => {
  const r = report();
  r.claims[1].status = 'quoted';
  r.claims[1].justification = 'Note.Quoted.claim1';
  r.claims[0].rests = [1];
  r.verified = r.verified.filter(k => k !== 1);
  r.axioms = [...r.axioms, 'Note.Quoted.claim1'];
  validateReport(r, source);
  assert.equal(sentenceStatus(r, r.sentences[2]), 'quoted');
  assert.equal(sentenceStatus(r, r.sentences[1]), 'text');
  assert.deepEqual(inspectorData(r)[1].claims[0].rests, [1]);
  const html = renderCompiledReader({title: 'Note', source, report: r, assets: {styles: [], script: 'reader.js'}});
  assert.match(html, /<p class="lm-verdict"><strong>\d+ of the \d+ claims that Leanify reads in this article (?:is|are) proved in Lean\.<\/strong> 1 is quoted from the literature and assumed \(1 of the proved claims rest on it\)\.<\/p>/);
  assert.match(html, /data-filter="quoted"/);
  // an axiom that is not a quoted claim of the report is refused
  const bad = report();
  bad.axioms = [...bad.axioms, 'Note.Quoted.claim1'];
  assert.throws(() => validateReport(bad, source), /nonstandard axiom/);
});

test('a sentence that ends at the end of a list ends before \\end', async () => {
  const src = String.raw`\begin{document}
\begin{theorem}
Then
\begin{enumerate}
\item $a\le b$,
\item $b\le c$.
\end{enumerate}
\end{theorem}
\end{document}`;
  const start = src.indexOf('Then'), stop = src.indexOf('\\end{enumerate}') + 1; // one character into \end
  const r = {article: 'n.tex', sourceHash: sourcePin(src), verified: [], axioms: [], definitions: [],
    claims: [{index: 0, sentence: 0, role: 'statement', cites: [], premises: [], status: 'unverified', rank: 0, reading: 'a', lean: 'a', meaningful: 'True', justification: '', module: ''}],
    sentences: [{index: 0, start, stop, line: 3, column: 1, environment: 'theorem', env: 1, label: '', outcome: 'compiled', definitions: [], claims: [0]}]};
  const marked = markSentences(src, r);
  assert.match(marked, /c\$\.\n[^\\\s]*0[^\\\s]*\\end\{enumerate\}/);
  assert.match(renderCompiledArticle({source: src, bibliography: '', report: r, config: {}, figureURL: x => x, sourceURL: 'n.tex', sourceDate: ''}), /data-sentence="0"/);
});

test('the proofs of the reader: the justification of a claim and the lemmas it uses', async () => {
  const {declarations, proofsOf} = await import('../reader/proofs.mjs');
  const fs = await import('node:fs'), os = await import('node:os'), path = await import('node:path');
  const lean = `import M\n\nnamespace J\n\n/-- A helper. -/\nprivate lemma sq_nonneg' (x : ℝ) : 0 ≤ x ^ 2 := by\n  positivity\n\n@[simp] theorem unused : True := trivial\n\n/-- Claim 1. -/\ntheorem proof1 : obligation1 := by\n  intro_premises\n  exact ⟨trivial, sq_nonneg' _⟩\n\ntheorem proof0 : obligation0 := by\n  intro_premises\n  exact c1\n\nend J\n`;
  const ds = declarations(lean, 'Proofs.lean');
  assert.deepEqual(ds.map(d => d.name), ["sq_nonneg'", 'unused', 'proof1', 'proof0']);
  assert.equal(ds[2].line, 12);
  assert.doesNotMatch(ds[2].code, /Claim 1|end J/);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'lm-proofs-'));
  fs.writeFileSync(path.join(dir, 'Proofs.lean'), lean);
  const p = proofsOf(report(), [path.join(dir, 'Proofs.lean')]);
  // what justifies a claim, and what that uses; not a declaration nothing refers to
  assert.deepEqual(Object.keys(p).sort(), ['proof0', 'proof1', "sq_nonneg'"]);
  assert.deepEqual(p.proof1.uses, ["sq_nonneg'"]);
  fs.rmSync(dir, {recursive: true});
});

test('the lenient reader shows what it does not render as its source', async () => {
  const {lenient, parseArticle, renderArticle} = await import('../reader/article.mjs');
  const src = String.raw`\title{T}\begin{document}\maketitle
A \mycommand{x} here.
\begin{myenv}
body
\end{myenv}
\end{document}`;
  assert.throws(() => renderArticle(parseArticle(src)), /Unsupported/);
  lenient(true);
  try {
    const html = renderArticle(parseArticle(src));
    assert.match(html, /article-unsupported[^>]*>\\mycommand\{x\}</);
    assert.match(html, /\\begin\{myenv\}/);
    assert.deepEqual([...new Set(lenient.skipped)].sort(), ['\\mycommand', 'environment myenv']);
  } finally { lenient(false); }
});

test('the two levels: the results first, and a sentence that is not read outside a statement is a note', () => {
  const page = r => renderCompiledReader({title: 'Note', source, report: r, assets: {styles: [], script: 'reader.js'}});
  const bar = html => html.match(/<header class="lm-bar">.*?<\/header>/s)[0];
  // every claim of the theorem is proved, and its proof is derived from its step
  const all = report();
  assert.deepEqual(levels(all), {results: 1, verified: 1, proofs: 1, derived: 1, unread: {statements: 0, elsewhere: 0}});
  assert.match(bar(page(all)), /<a class="lm-results lm-results-verified" href="#lm-summary"[^>]*>1 of 1 result verified<\/a>/);
  assert.match(page(all), /<ul class="lm-levels"><li><strong>Results:<\/strong> 1 of 1 verified\. .*?<li><strong>Printed proofs:<\/strong> 1 of 1 derived sentence by sentence\./);
  // a sentence of the proof that is not read: the theorem stays verified, and the bar notes it without an alert
  const inProof = report();
  inProof.sentences[2] = {...inProof.sentences[2], outcome: 'failed', claims: [], message: 'unknown notation'};
  inProof.claims = [{...inProof.claims[0], premises: [], status: 'companion'}];
  inProof.verified = [0];
  assert.deepEqual(levels(inProof), {results: 1, verified: 1, proofs: 1, derived: 0, unread: {statements: 0, elsewhere: 1}});
  assert.match(bar(page(inProof)), /1 of 1 result verified<\/a><span class="lm-alerts"><button type="button" class="lm-alert lm-failed lm-quiet" data-step="failed"[^>]*>.*?<\/span>1 sentence not read</);
  assert.match(page(inProof), /<strong>Printed proofs:<\/strong> 0 of 1 derived sentence by sentence; 1 sentence of the proofs, examples and running text is not read\./);
  // a sentence of the statement that is not read: the theorem is not verified, and the alert stays
  const inStatement = report();
  inStatement.sentences[1] = {...inStatement.sentences[1], outcome: 'failed', claims: [], message: 'unknown notation'};
  inStatement.sentences[2] = {...inStatement.sentences[2], claims: []};
  inStatement.claims = [];
  inStatement.verified = [];
  assert.deepEqual(levels(inStatement).unread, {statements: 1, elsewhere: 0});
  const html = bar(page(inStatement));
  assert.match(html, /class="lm-alert lm-failed" data-step="failed"[^>]*>.*?<\/span>1 not compiled</);
  assert(!html.includes('lm-results') && !html.includes('lm-quiet'));
});

test('bibliography credits remain separate from the proof graph', () => {
  const r = report();
  r.claims[0].attribution = ['Smith', 'Jones'];
  const claim = inspectorData(r)[1].claims[0];
  assert.deepEqual(claim.attribution, ['Smith', 'Jones']);
  assert.deepEqual(claim.cites, []);
  assert.deepEqual(claim.premises.map(p => p.claim), [1]);
  assert.equal(claim.status, 'text');
});

test('cited results in the compiled article still need proofs', () => {
  const r = JSON.parse(readFileSync(new URL('./ProseForms/article.leanify.json', import.meta.url), 'utf8'));
  const credited = r.claims.filter(c => c.attribution);
  assert.deepEqual(credited.map(c => c.attribution), [['Smith'], ['Algebra', 'Roots'], ['Squares']]);
  for (const c of credited) {
    assert.equal(c.status, 'unverified');
    assert.deepEqual(c.cites, []);
    assert.deepEqual(c.premises, []);
    assert.deepEqual(c.rests, []);
  }
  const local = r.claims.find(c => c.cites.includes('positive'));
  assert.equal(local.attribution, undefined);
  assert.equal(local.status, 'unverified');
});
