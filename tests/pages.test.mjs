import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {renderChanges} from '../reader/changes.mjs';
import {sourcePin, renderCompiledReader, withoutStrayLabels, markSentences} from '../reader/reader.mjs';
import {proofFiles, proofsOf} from '../reader/proofs.mjs';
import {projectOf, stamped, writeReaderPages} from '../reader/pages.mjs';

const source = String.raw`\title{A compiled note}
\author{A mathematician}
\begin{document}
\maketitle
\section{Squares}
For a real number $x$, let $q(x)\coloneqq x^2$.
\begin{theorem}[Squares]\label{thm:q}
Every real number $x$ satisfies $q(x)\ge0$.
\end{theorem}
\begin{proof}
Squares are nonnegative.
\end{proof}
\section{More}\label{sec:more}
Nothing more.
\end{document}`;
const at = needle => source.indexOf(needle);

function report() {
  const sentence = (index, start, stop, environment, extra) => ({index, start, stop, line: 1, column: 1, environment, env: index, label: '', ...extra});
  return {
    article: 'note.tex', namespace: 'Papers.Note.Source', leanify: '0.11.0', sourceHash: sourcePin(source), verified: [0], axioms: ['propext', 'Quot.sound'], notDefined: [],
    definitions: [{index: 0, name: 'q', symbol: 'q', key: 'q', sentence: 0, lean: 'fun x => x ^ 2', wellDefined: 'True', justification: 'Papers.Note.Source.Proofs.defined0', module: 'Papers.Note.Source.Proofs'}],
    claims: [{index: 0, sentence: 1, role: 'statement', cites: [], premises: [], status: 'companion', rank: 0, reading: '\\forall x, q(x)\\ge 0', lean: '∀ x, 0 ≤ q x',
      meaningful: 'True', justification: 'Papers.Note.Source.Proofs.proof0', module: 'Papers.Note.Source.Proofs'}],
    sentences: [
      sentence(0, at('For a real'), at('x^2$.') + 5, 'text', {outcome: 'compiled', definitions: [0], claims: []}),
      sentence(1, at('Every real'), at('ge0$.') + 5, 'theorem', {outcome: 'compiled', definitions: [], claims: [0], label: 'thm:q'}),
      sentence(2, at('Squares are'), at('nonnegative.') + 12, 'proof', {outcome: 'prose'}),
      // the backslash of the label of the next heading, left as a sentence of the proof
      sentence(3, at('\\label{sec:more}'), at('\\label{sec:more}') + 1, 'proof', {outcome: 'prose'}),
    ],
  };
}

/** A repository with the article in `Papers/Note/Source` and its development one folder up. */
function repository() {
  const top = fs.mkdtempSync(path.join(os.tmpdir(), 'leanify-pages-'));
  const dir = path.join(top, 'Papers/Note/Source');
  fs.mkdirSync(dir, {recursive: true});
  fs.writeFileSync(path.join(top, 'lakefile.toml'), 'name = "notes"\n');
  fs.writeFileSync(path.join(top, 'lean-toolchain'), 'leanprover/lean4:v4.34.0\n');
  fs.writeFileSync(path.join(top, 'lake-manifest.json'), JSON.stringify({packages: [{name: 'leanify', rev: 'b'.repeat(40)}]}));
  fs.writeFileSync(path.join(dir, 'note.tex'), source);
  fs.writeFileSync(path.join(dir, 'note.leanify.json'), JSON.stringify(report()));
  fs.writeFileSync(path.join(dir, 'note.leanify.md'), '# Leanify report\n');
  fs.writeFileSync(path.join(dir, 'reader.json'), JSON.stringify({title: 'The note, compiled', development: ['..']}));
  fs.writeFileSync(path.join(dir, 'Proofs.lean'), 'theorem proof0 : obligation0 := by\n  exact Bridge.claim0\n\ntheorem defined0 : True := trivial\n');
  fs.writeFileSync(path.join(dir, 'Bridge.lean'), 'theorem claim0 : claim0 := by\n  exact main_result\n\ntheorem unused : True := trivial\n');
  fs.writeFileSync(path.join(dir, 'Compiled.lean'), 'theorem claim0 : True := trivial\n');
  fs.writeFileSync(path.join(top, 'Papers/Note/Main.lean'), 'theorem main_result : True := trivial\n');
  return {top, dir, tex: path.join(dir, 'note.tex')};
}

test('the comparison tracks both line ranges, highlights words and escapes both drafts', () => {
  const before = 'drop\r\nkeep\r\nEvery <script>\r\nend\r\n';
  const edited = 'keep\nEvery &number\nend\nextra\n';
  const html = renderChanges({before, source: edited, title: '<title>'});
  assert.match(html, /3 changed blocks/);
  assert.match(html, /Original · L3/);
  assert.match(html, /Edited · L2/);
  assert.match(html, /Every <del>&lt;script&gt;<\/del>/);
  assert.match(html, /Every <ins>&amp;number<\/ins>/);
  assert.doesNotMatch(html, /<script>|<title><title>/);
  assert.ok(html.includes(sourcePin(edited)));
  assert.match(renderChanges({before, source: before.replaceAll('\r', ''), title: ''}), /No source changes/);
  assert.match(renderChanges({before: 'x', source: 'x\n', title: ''}), /No final newline/);
});

test('rendered edits keep both formulas, checked diagnostics and pinned editor notes distinct', () => {
  const before = source.replace('Every real number $x$ satisfies $q(x)\\ge0$.', 'Clearly $q(x)>0$.');
  const notes = {original: sourcePin(before), edited: sourcePin(source), reasons: ['Include <zero> & specify the domain.']};
  const checks = {before: {findings: [{line: 8, message: 'Cannot read <Clearly>'}, {line: 2, message: 'Other warning'}]},
    after: {findings: [], sentences: [{line: 8, outcome: 'compiled', claims: [0]}]}};
  const html = renderChanges({before, source, title: 'Squares', checks, notes});
  const passage = html.slice(html.indexOf('id="review-1"'), html.indexOf('<h2 id="source">'));
  assert.match(passage, /review-old[\s\S]*Clearly <span class="katex"/);
  assert.match(passage, /review-new[\s\S]*Every real number <span class="katex"/);
  assert.match(passage, /Cannot read &lt;Clearly&gt;/);
  assert.doesNotMatch(passage, /Other warning/);
  assert.match(passage, /Leanify read a claim here/);
  assert.match(passage, /Include &lt;zero&gt; &amp; specify/);
  assert.match(passage, /href="#edit-1"/);
  assert.throws(() => renderChanges({before, source: source + ' ', notes}), /source pins/);
  assert.throws(() => renderChanges({before, source, notes: {...notes, reasons: []}}), /one reason/);
});

test('a removed paragraph stays in context, with no invented justification', () => {
  const before = source.replace('Nothing more.', 'Omitted paragraph.\n\nNothing more.');
  const html = renderChanges({before, source, title: 'Note'});
  assert.match(html, /review-old[\s\S]*Omitted paragraph\.[\s\S]*No reason recorded[\s\S]*Nothing more\./);
  assert.doesNotMatch(html, /class="review-new"/);
});

test('a comparison works before certification and is only included on request', t => {
  const {top, tex, dir} = repository();
  t.after(() => fs.rmSync(top, {recursive: true, force: true}));
  const out = path.join(top, 'reader');
  const original = path.join(top, 'old.tex');
  const changes = path.join(out, 'changes.html');
  const index = path.join(out, 'index.html');
  fs.writeFileSync(original, 'private draft');
  const run = (...args) => spawnSync(process.execPath, ['reader/build.mjs', tex, '--out', out, ...args], {encoding: 'utf8'});
  const reportFile = path.join(dir, 'note.leanify.json');
  fs.rmSync(reportFile);
  assert.equal(run('--changes-only').status, 2);
  const result = run('--changes-only', '--original', original);
  assert.equal(result.status, 0, result.stderr);
  assert.ok(fs.existsSync(path.join(out, 'katex/katex.min.css')));
  assert.ok(!fs.existsSync(index));
  assert.match(fs.readFileSync(changes, 'utf8'), /<del>private<\/del>/);
  assert.equal(run('--original', original).status, 1);
  fs.writeFileSync(reportFile, JSON.stringify(report()));
  writeReaderPages({texPath: tex, out, before: 'private draft'});
  assert.match(fs.readFileSync(index, 'utf8'), /href="changes.html">Changes/);
  assert.match(fs.readFileSync(changes, 'utf8'), /href="index.html">Back to article/);
  writeReaderPages({texPath: tex, out});
  assert.ok(!fs.existsSync(changes));
  assert.doesNotMatch(fs.readFileSync(index, 'utf8'), /changes.html/);
});

test('the proofs of an article are those beside it, then its development, by their paths in the repository', () => {
  const {top, tex} = repository();
  const files = proofFiles(tex, 'Papers.Note.Source', {development: ['..']});
  assert.deepEqual(files.map(f => path.relative(top, f).split(path.sep).join('/')), ['Papers/Note/Source/Bridge.lean', 'Papers/Note/Source/Proofs.lean', 'Papers/Note/Main.lean']);
  const proofs = proofsOf(report(), files, {root: top});
  assert.deepEqual(Object.keys(proofs), ['proof0', 'claim0', 'main_result', 'defined0']);
  assert.deepEqual({file: proofs.claim0.file, line: proofs.claim0.line, uses: proofs.claim0.uses}, {file: 'Papers/Note/Source/Bridge.lean', line: 1, uses: ['main_result']});
  assert.equal(proofs.main_result.file, 'Papers/Note/Main.lean');
  // without the folder of the repository a file goes by its name
  assert.equal(proofsOf(report(), files).claim0.file, 'Bridge.lean');
});

test('the backslash of a label is no sentence of the proof before it', () => {
  const read = withoutStrayLabels(report(), source);
  assert.equal(read.sentences[3].environment, 'text');
  assert.equal(read.sentences[2].environment, 'proof');
  assert.doesNotMatch(markSentences(source, read), /\\label[^{]/);
  const whole = report();
  whole.sentences.pop();
  assert.equal(withoutStrayLabels(whole, source), whole);
});

test('the bar of the reader has the way back and one link; the article begins the reading column, the overview is beside it', () => {
  const html = renderCompiledReader({title: 'T', source, bibliography: '', report: report(), config: {}, assets: {styles: ['reader.css'], script: 'reader.js'},
    links: [{href: 'verify/', label: 'Source files & verification'}], home: {href: '/all/', title: 'All articles'},
    leanSource: 'https://example.org/blob/abc/', sourceName: 'Papers/Note/Source/note.tex', guide: 'verify/'});
  assert(html.includes('<header class="lm-bar"><a class="lm-brand" href="/all/" title="All articles">Leanify</a>'));
  assert(html.includes('<nav class="lm-links"><a href="verify/">Source files &amp; verification</a></nav>'));
  assert.match(html, /<details class="lm-evidence" open><summary>Verification · 1\/1 results/);
  // nothing stands between the bar and the article: no summary, no links under the title
  assert.match(html, /<main id="lm-article" tabindex="-1">\s*<article class="mirror-full-article">/);
  assert(!html.includes('Published source') && !html.includes('Verification map') && !html.includes('Further files'));
  assert.match(html, /<\/main>\s*<aside class="lm-side" aria-label="What Lean checked">\s*<section class="lm-overview" id="lm-summary">/);
  assert(html.includes('<div class="lm-inspector" aria-label="Sentence inspector" aria-live="polite" hidden></div></aside>'));
  // (all is proved: the bar has no button for what is open)
  assert(!html.includes('lm-alert'));
  assert.match(html, /<script id="lm-site" type="application\/json">\{"source":"https:\/\/example.org\/blob\/abc\/"\}<\/script><script id="lm-data"/);
  // how to read the page is in a box that opens; the summary says the verdict and shows the statuses
  assert(html.includes('<details class="lm-about"><summary>How to read this page</summary><p>This page renders <code>Papers/Note/Source/note.tex</code>') && html.includes('<a href="verify/">Source files and verification</a>'));
  assert(html.includes('Proved in Lean, as read from the text') && /<p class="lm-verdict lm-verdict-proved"><strong>(?:All \d+ claims|The one claim) that Leanify reads in this article (?:is|are) proved in Lean\.<\/strong><\/p>/.test(html));
  // without them the bar has the name alone
  const plain = renderCompiledReader({title: 'T', source, bibliography: '', report: report(), config: {}, assets: {styles: [], script: 'reader.js'}});
  assert(plain.includes('<span class="lm-brand">Leanify</span>') && plain.includes('<nav class="lm-links"></nav>') && !plain.includes('Source files and verification'));
});

test('the pages of an article: the reader, the Lean version, and the files with the guide', () => {
  const {top, tex} = repository();
  const out = path.join(top, 'site');
  const repo = {url: 'https://github.com/someone/notes', commit: 'a'.repeat(40), top, date: '2026-01-31'};
  const pages = writeReaderPages({texPath: tex, out, repository: repo, home: '../index.html', strict: true});
  for (const file of ['index.html', 'lean/index.html', 'lean/note.lean', 'verify/index.html', 'proofs.js', 'note.tex', 'note.leanify.json', 'note.leanify.md'])
    assert(fs.existsSync(path.join(out, file)), file);
  const page = fs.readFileSync(path.join(out, 'index.html'), 'utf8');
  assert.match(page, /<title>The note, compiled · Leanify<\/title>/);
  assert(page.includes('<a class="lm-brand" href="../index.html">') && page.includes('<nav class="lm-links"><a href="lean/index.html">Lean</a><a href="verify/index.html">Source files and verification</a><a href="https://corrram.github.io/leanify/">What is Leanify?</a></nav>'));
  assert.match(page, /href="standalone\.css\?v=[0-9a-f]{10}"><link rel="stylesheet" href="reader\.css\?v=[0-9a-f]{10}">/);
  assert.match(page, /src="proofs\.js\?v=[0-9a-f]{10}"><\/script><script defer src="reader\.js\?v=[0-9a-f]{10}">/);
  assert(page.includes(`"source":"https://github.com/someone/notes/blob/${'a'.repeat(40)}/"`));
  assert(page.includes('This page renders <code>Papers/Note/Source/note.tex</code>'));
  // (what the page was made from: the Leanify of the report, the commit and its day, the pin of the text)
  assert.match(page, /<p class="lm-small lm-stamp">Certified with <a href="https:\/\/corrram\.github\.io\/leanify\/">Leanify<\/a> 0\.11\.0 \(<code>bbbbbbb<\/code>\) and Lean v4\.34\.0\. This page is made from commit <a href="https:\/\/github\.com\/someone\/notes\/tree\/a{40}"><code>aaaaaaa<\/code><\/a> of 31 January 2026\. The commands to check it are under <a href="verify\/index\.html">Source files and verification<\/a>\. Pin of the article’s text: <code>fnv1a64:[0-9a-f]{16}<\/code>\.<\/p>/);
  // (the files of the article are listed on the page of the guide, not on the article)
  assert(!page.includes('note.leanify.md') && page.includes('href="lean/index.html"'));
  assert.equal(pages.proofs.main_result.file, 'Papers/Note/Main.lean');
  const lean = fs.readFileSync(path.join(out, 'lean/index.html'), 'utf8');
  assert(lean.includes('<a class="lm-brand" href="../../index.html">') && lean.includes('href="../reader.css?v='));
  assert(lean.includes('<a href="../index.html">Article</a><a href="../verify/index.html">Source files and verification</a>'));
  assert(lean.includes('Theorem 1.1 (Squares)') && lean.includes(`href="https://github.com/someone/notes/blob/${'a'.repeat(40)}/Papers/Note/Source/Bridge.lean#L1"`));
  assert.match(fs.readFileSync(path.join(out, 'lean/note.lean'), 'utf8'), /The files that Lean checks are in Papers\/Note\/Source/);
  const guide = fs.readFileSync(path.join(out, 'verify/index.html'), 'utf8');
  // (the fixture has no module Certified, so no archive: the commands take the repository)
  for (const line of ['git clone https://github.com/someone/notes.git', 'lake build Papers.Note.Source.Certified', 'Lean v4.34.0', `https://github.com/Corrram/leanify/tree/${'b'.repeat(40)}`])
    assert(guide.includes(line), line);
  assert(!fs.existsSync(path.join(out, 'Note.zip')) && !guide.includes('vg-button'));
  // single files, in one line: the source, all statements, the reports, the folder of the repository
  for (const file of ['<a href="../note.tex">note.tex</a>', '<a href="../lean/note.lean">note.lean (all statements)</a>',
    `<a href="https://github.com/someone/notes/tree/${'a'.repeat(40)}/Papers/Note/Source" rel="noopener">the folder in the repository</a>`,
    '<a href="../note.leanify.md">note.leanify.md</a>', '<a href="../note.leanify.json">note.leanify.json</a>'])
    assert(guide.includes(file), file);
  assert(guide.includes('<nav class="lm-links"><a href="../index.html">Article</a><a href="https://corrram.github.io/leanify/">What is Leanify?</a></nav>'));
  assert.equal(projectOf(tex), top);

  // without an address of the repository: the page has the files and no commands, and the proofs go by their file names
  const alone = writeReaderPages({texPath: tex, out, repository: {}, strict: true});
  const files = fs.readFileSync(path.join(out, 'verify/index.html'), 'utf8');
  assert(!alone.guide && files.includes('Single files:') && files.includes('<a href="../note.tex">note.tex</a>') && files.includes('What this does not check'));
  assert(!files.includes('git clone') && !files.includes('lake build') && !files.includes('the folder in the repository'));
  assert(fs.readFileSync(path.join(out, 'index.html'), 'utf8').includes('<a href="verify/index.html">Source files and verification</a>'));
  assert.equal(alone.proofs.claim0.file, 'Bridge.lean');
});

test('a site gives the pages its own addresses', () => {
  const {top, tex} = repository();
  const out = path.join(top, 'site/leanify/note');
  writeReaderPages({texPath: tex, out, repository: {url: 'https://github.com/someone/notes', commit: 'a'.repeat(40), top}, strict: true,
    address: file => '/s/leanify/note/' + file, asset: name => stamped('/s/assets/leanify/' + name, name), home: {href: '/s/leanify/', title: 'All articles'},
    more: [{href: '/s/companions/note/', label: 'the original article'}], shortTitle: 'The note'});
  const page = fs.readFileSync(path.join(out, 'index.html'), 'utf8');
  assert(page.includes('<nav class="lm-links"><a href="/s/leanify/note/lean/">Lean</a><a href="/s/leanify/note/verify/">Source files and verification</a><a href="https://corrram.github.io/leanify/">What is Leanify?</a></nav>'));
  assert.match(page, /href="\/s\/assets\/leanify\/reader\.css\?v=[0-9a-f]{10}"/);
  const guide = fs.readFileSync(path.join(out, 'verify/index.html'), 'utf8');
  assert(!page.includes('/s/companions/note/') && guide.includes('<a href="/s/companions/note/">the original article</a>') && guide.includes('<a href="/s/leanify/note/lean/">Lean version</a>'));
  assert(guide.includes('<a class="lm-brand" href="/s/leanify/" title="All articles">') && guide.includes('<title>The note · Source files and verification · Leanify</title>'));
  assert(guide.includes('href="/s/leanify/note/note.tex"'));
  // where the article is published stands in the list of the files, unless that is its own repository
  const at = sourceURL => { writeReaderPages({texPath: tex, out, repository: {url: 'https://github.com/someone/notes', commit: 'a'.repeat(40), top}, strict: true, sourceURL}); return fs.readFileSync(path.join(out, 'verify/index.html'), 'utf8'); };
  assert(at('https://arxiv.org/abs/0000.00000').includes('<a href="https://arxiv.org/abs/0000.00000" rel="noopener">the published article</a>'));
  assert(!at('https://github.com/someone/notes/tree/main/Papers/Note/Source').includes('the published article'));
});

test('the archive of an article: the files that its certificate imports, as a Lake project', async () => {
  const {importClosure, projectFiles, zip} = await import('../reader/bundle.mjs');
  const {top, dir, tex} = repository();
  fs.writeFileSync(path.join(dir, 'Certified.lean'), 'import Papers.Note.Source.Proofs\nimport Leanify.Certify\n');
  fs.writeFileSync(path.join(dir, 'Proofs.lean'), 'import Papers.Note.Main\n-- import Papers.Other\ntheorem proof0 : True := trivial\n');
  fs.mkdirSync(path.join(top, 'Papers/Other'), {recursive: true});
  fs.writeFileSync(path.join(top, 'Papers/Other.lean'), 'theorem other : True := trivial\n');
  assert.deepEqual(importClosure(top, 'Papers.Note.Source.Certified'), ['Papers/Note/Main.lean', 'Papers/Note/Source/Certified.lean', 'Papers/Note/Source/Proofs.lean']);
  const files = projectFiles(top, 'Papers.Note.Source.Certified', dir);
  // (the project's settings, the imported files, and the files beside the article; no other article)
  for (const file of ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'Papers/Note/Main.lean', 'Papers/Note/Source/note.tex', 'Papers/Note/Source/note.leanify.json', 'Papers/Note/Source/Bridge.lean'])
    assert(files.includes(file), file);
  assert(!files.includes('Papers/Other.lean'));
  assert.equal(projectFiles(top, 'Papers.Missing.Certified', dir), null);
  const out = path.join(top, 'site');
  writeReaderPages({texPath: tex, out, repository: {}, strict: true});
  const archive = fs.readFileSync(path.join(out, 'Note.zip'));
  assert.equal(archive.readUInt32LE(0), 0x04034b50);
  assert(archive.includes('Note/Papers/Note/Source/note.tex') && archive.includes('Note/lakefile.toml') && !archive.includes('Other.lean'));
  assert(zip([{name: 'b', bytes: Buffer.from('x')}, {name: 'a', bytes: Buffer.from('y')}]).equals(zip([{name: 'a', bytes: Buffer.from('y')}, {name: 'b', bytes: Buffer.from('x')}])));
  const guide = fs.readFileSync(path.join(out, 'verify/index.html'), 'utf8');
  assert(guide.includes('<a class="vg-button" href="../Note.zip" download>Download Note.zip</a>') && guide.includes('unzip Note.zip\ncd Note\nlake exe cache get\nlake build Papers.Note.Source.Certified'));
});
