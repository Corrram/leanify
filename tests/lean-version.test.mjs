import test from 'node:test';
import assert from 'node:assert/strict';
import {argumentOf, leanSections, leanText, linkDefinitions, renderLeanVersion, resultHeadings} from '../reader/lean-version.mjs';

const report = {
  leanify: '0.11.0', sourceHash: 'fnv1a64:0', namespace: 'Papers.P.Source', axioms: ['propext'],
  sentences: [
    {index: 0, outcome: 'compiled', environment: 'text', label: '', env: 0, line: 3, definitions: [0], claims: []},
    {index: 1, outcome: 'prose', environment: 'text', label: '', env: 0, line: 4},
    {index: 2, outcome: 'compiled', environment: 'theorem', label: 'thm:main', env: 1, line: 8, definitions: [], claims: [0]},
    {index: 3, outcome: 'compiled', environment: 'proof', label: '', env: 2, line: 12, definitions: [], claims: [1]},
    {index: 4, outcome: 'compiled', environment: 'text', label: '', env: 0, line: 20, definitions: [1], claims: []},
  ],
  definitions: [
    {name: 'Phi', symbol: '\\Phi', lean: 'fun x => x + 1', justification: 'Papers.P.Source.Proofs.defined0'},
    {name: 'e', symbol: 'e', lean: 'Phi 0', justification: 'Papers.P.Source.Proofs.defined1'},
  ],
  claims: [
    {role: 'statement', status: 'companion', reading: 'x<\\Phi(x)', lean: '∀ (x : ℝ), x < Phi x', premises: [], justification: 'Papers.P.Source.Proofs.proof0'},
    {role: 'proof step', status: 'text', reading: '0<1', lean: '0 < 1', premises: [0], justification: 'Papers.P.Source.Proofs.proof1'},
  ],
};
const proofs = {
  proof0: {code: 'theorem proof0 : obligation0 := by\n  exact Bridge.claim0', file: 'Papers/P/Source/Proofs.lean', line: 5, uses: ['claim0']},
  claim0: {code: 'theorem claim0 : claim0 := by\n  intro x\n  simp [Phi]', file: 'Papers/P/Source/Bridge.lean', line: 9, uses: []},
  proof1: {code: 'theorem proof1 : obligation1 := by\n  norm_num', file: 'Papers/P/Source/Proofs.lean', line: 9, uses: []},
};
const headings = {'thm:main': {text: 'Theorem 1.1 (Main)', html: 'Theorem 1.1 (Main)'}};

test('an entry of the certificate that hands over is followed to the lemma with the argument', () => {
  assert.equal(argumentOf('proof0', proofs).name, 'claim0');
  assert.equal(argumentOf('proof1', proofs).name, 'proof1');
  assert.equal(argumentOf('missing', proofs), null);
});

test('the sections follow the article: running text, a result, its proof, running text again', () => {
  const sections = leanSections(report, {headings, proofs});
  assert.deepEqual(sections.map(s => [s.kind, s.title, s.items.map(i => i.kind + i.index)]), [
    ['text', 'Running text', ['definition0']],
    ['result', 'Theorem 1.1 (Main)', ['claim0']],
    ['proof', 'Proof of Theorem 1.1 (Main)', ['claim1']],
    ['text', 'Running text', ['definition1']],
  ]);
  assert.equal(new Set(sections.map(s => s.id)).size, 4);
});

test('the text states every definition and claim and names its proof', () => {
  const text = leanText(report, leanSections(report, {headings, proofs}), {title: 'T', folder: 'Papers/P/Source'});
  assert.match(text, /The files that Lean checks are in Papers\/P\/Source/);
  assert.match(text, /\/-! ## Theorem 1\.1 \(Main\) \(thm:main\) -\/\n\n\/-- Claim 0, statement \(line 8\): proved\. Proof: Papers\/P\/Source\/Bridge\.lean, line 9 \(claim0\) -\/\ntheorem claim0 :\n  ∀ \(x : ℝ\), x < Phi x/);
  assert.match(text, /Claim 1, proof step \(line 12\): proved, derived from the claims it cites, from claim 0\./);
  assert.match(text, /def Phi :=\n  fun x => x \+ 1/);
});

test('names of definitions are linked, bound variables and longer names are not', () => {
  const names = new Set(['Phi', 'e', 'rho']);
  const link = n => `[${n}]`;
  assert.equal(linkDefinitions('∀ (x e : ℝ), Phi x < e ∧ Foo.rho x = rho', names, link), '∀ (x e : ℝ), [Phi] x &lt; e ∧ Foo.rho x = [rho]');
  assert.equal(linkDefinitions('∃ x, rho x = e', names, link), '∃ x, [rho] x = [e]');
  assert.equal(linkDefinitions('fun e => e + Phi e', names, link), 'fun e =&gt; e + [Phi] e');
});

test('the page is the file, line by line, with links to the sentence, the definitions and the proof', () => {
  const file = {title: 'T', folder: 'Papers/P/Source', sourceURL: 'https://example.org/tree/abc/Papers/P/Source'};
  const sections = leanSections(report, {headings, proofs});
  const html = renderLeanVersion(report, sections, {...file, sourceName: 'Papers/P/Source/article.tex',
    assets: {styles: []}, links: [], reader: '/r/', home: {href: '/all/', title: 'All articles'}, leanSource: 'https://example.org/blob/abc/', download: '/r/lean/article.lean'});
  assert.match(html, /<a class="lm-brand" href="\/all\/" title="All articles">Leanify<\/a>/);
  // the text of the page's listing is the text of the file
  const shown = /<pre class="lv-file"><code>(.*)<\/code><\/pre>/s.exec(html)[1].replace(/<[^>]+>/g, '')
    .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&amp;/g, '&');
  const text = leanText(report, sections, file);
  assert.equal(shown, text);
  assert.equal((html.match(/<span class="lv-l" id="L\d+">/g) ?? []).length, text.split('\n').length - 1);
  assert.match(html, /<code class="lv-file-name">article\.lean<\/code>/);
  assert.match(html, /printed from the certificate of <code>Papers\/P\/Source\/article\.tex<\/code>/);
  assert.match(html, /<a href="\/r\/lean\/article\.lean" download>Download<\/a> · <a href="https:\/\/example\.org\/tree\/abc\/Papers\/P\/Source" rel="noopener">The files that Lean checks<\/a>/);
  // a statement: its anchor, its sentence, the definitions it uses, the line of its proof
  assert.match(html, /<span class="lv-c" id="claim-0">\/-- Claim 0, statement \(<a href="\/r\/#sentence-3">line 8<\/a>\): proved\. Proof: <a href="https:\/\/example\.org\/blob\/abc\/Papers\/P\/Source\/Bridge\.lean#L9" rel="noopener">Papers\/P\/Source\/Bridge\.lean, line 9<\/a> \(claim0\) -\/<\/span>/);
  assert.match(html, /<span class="lv-k">theorem<\/span> <span class="lv-n">claim0<\/span> :/);
  assert.match(html, /x &lt; <a class="lm-def" href="#definition-0">Phi<\/a> x/);
  assert.match(html, /from claim <a href="#claim-0">0<\/a>\./);
  assert.match(html, /<span class="lv-h" id="lv-\d+">\/-! ## <a href="\/r\/#article-thm-main">Theorem 1\.1 \(Main\)<\/a> \(thm:main\) -\/<\/span>/);
  assert.match(html, /<details class="lm-results"><summary>Results <span class="lm-count">1<\/span>/);
  // a definition does not link to itself
  assert.match(html, /id="definition-0"/);
  assert.doesNotMatch(html, /<span class="lv-n"><a/);
});

test('the heading of a result is read from the rendered page, a formula as its source', () => {
  const html = '<section class="article-result" data-result-kind="theorem" id="article-thm-main"><h3>Theorem 1.1 (<a href="#x">Main</a> for <span class="katex"><span class="katex-mathml"><math><semantics><mrow><mi>x</mi></mrow><annotation encoding="application/x-tex">x</annotation></semantics></math></span><span class="katex-html" aria-hidden="true"><span class="base">x</span></span></span>).</h3>';
  const found = resultHeadings(html, report);
  assert.deepEqual(Object.keys(found), ['thm:main']);
  assert.equal(found['thm:main'].text, 'Theorem 1.1 (Main for $x$)');
  assert.doesNotMatch(found['thm:main'].html, /<a /);
});
