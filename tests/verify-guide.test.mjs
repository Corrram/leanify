import test from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {certificateFacts, gitBlobId, renderVerifyGuide, sampleClaim} from '../reader/verify-guide.mjs';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

const report = {
  namespace: 'Papers.Demo.Source', leanify: '0.11.0', sourceHash: 'fnv1a64:0123456789abcdef', article: 'article.tex',
  axioms: ['propext', 'Classical.choice', 'Quot.sound'], notDefined: ['continuous'],
  sentences: [
    {index: 0, outcome: 'prose', environment: 'text', label: null},
    {index: 1, outcome: 'compiled', environment: 'text', label: null},
    {index: 2, outcome: 'compiled', environment: 'lemma', label: 'lem:a'},
    {index: 3, outcome: 'failed', environment: 'proof', label: 'lem:a'},
  ],
  claims: [
    {index: 0, sentence: 1, status: 'companion', module: 'Papers.Demo.Source.Proofs'},
    {index: 1, sentence: 2, status: 'text', module: 'Papers.Demo.Source.Proofs'},
    {index: 2, sentence: 2, status: 'unverified', module: 'Papers.Demo.Source.Proofs'},
  ],
  definitions: [{name: 'rho', justification: 'Papers.Demo.Source.Defined.wellDefined0'}],
};
const options = {
  title: 'A <demo> article', folder: 'Papers/Demo/Source', development: 'Papers/Demo', reader: '/s/leanify/demo/', leanVersion: '/s/leanify/demo/lean/', articleURL: '/s/leanify/demo/article.tex',
  repository: 'https://github.com/Corrram/lean-verifications', commit: 'a'.repeat(40), toolchain: 'leanprover/lean4:v4.34.0', leanifyRevision: 'b'.repeat(40),
  articleBlob: 'c'.repeat(40), assets: {icon: '', styles: ['/s/assets/reader.css']}, links: [{href: '/s/leanify/demo/', label: 'Article'}],
};

test('the blob id is the one git prints', () => {
  const file = path.join(root, 'lean-toolchain');
  assert.equal(gitBlobId(fs.readFileSync(file)), execFileSync('git', ['hash-object', '--no-filters', file], {encoding: 'utf8'}).trim());
});

test('the numbers are those of the report', () => {
  assert.deepEqual(certificateFacts(report), {claims: 3, text: 1, companion: 1, quoted: 0, refuted: 0, unverified: 1, definitions: 1, defined: 1, assumed: 0,
    sentences: 4, read: 2, failed: 1, axioms: ['propext', 'Classical.choice', 'Quot.sound'], given: ['continuous']});
  const assumed = certificateFacts({...report, definitions: [...report.definitions, {name: 'sigma', justification: 'Papers.Demo.Source.Assumed.wellDefined1'}]});
  assert.deepEqual([assumed.definitions, assumed.defined, assumed.assumed], [2, 1, 1]);
});

test('the claim to look at is a proved claim of a result', () => {
  assert.equal(sampleClaim(report).index, 1);
  assert.equal(sampleClaim({...report, claims: report.claims.slice(0, 1)}).index, 0);
  assert.equal(sampleClaim({...report, claims: []}), null);
});

test('the guide: the archive, the build, and the two things to check', () => {
  const html = renderVerifyGuide(report, {...options, bundle: {href: '/s/leanify/demo/Demo.zip', name: 'Demo', files: 12, bytes: 34567}, reportHash: 'd'.repeat(64)});
  assert(html.includes('<a class="vg-button" href="/s/leanify/demo/Demo.zip" download>Download Demo.zip</a>') && html.includes('12 files, 35 kB'));
  assert(html.includes('unzip Demo.zip\ncd Demo\nlake exe cache get\nlake build Papers.Demo.Source.Certified') && !html.includes('git clone'));
  // what the build prints, with the claim that is not verified
  assert(html.includes('3 claims: 1 derived in the text from their citations, 1 justified by companion proofs, 0 refuted, 1 unverified') && html.includes('<strong>1 unverified</strong>'));
  assert(html.includes('proved 2 of the 3 claims'));
  // the translation: the file that the build writes, and one statement from Lean
  assert(html.includes('sha256sum Papers/Demo/Source/article.leanify.json') && html.includes('d'.repeat(64)) && html.includes('certutil -hashfile Papers\\Demo\\Source\\article.leanify.json SHA256'));
  for (const line of ['<code>Papers/Demo/Source/Article.lean</code>', '#print Papers.Demo.Source.claim1', '#check Papers.Demo.Source.verified1', '#print axioms Papers.Demo.Source.certificate', 'fnv1a64:0123456789abcdef'])
    assert(html.includes(line), line);
  assert(html.includes('Notions taken as given') && html.includes('1 more did not compile'));
  assert(html.includes('A &lt;demo&gt; article') && !html.includes('<demo>'));
  assert(html.includes(`https://github.com/Corrram/leanify/tree/${'b'.repeat(40)}`) && html.includes(`https://github.com/Corrram/lean-verifications/tree/${'a'.repeat(40)}`));
});

test('without an archive the commands take the repository, in the folder of the project', () => {
  const html = renderVerifyGuide({...report, namespace: 'Note', article: 'note.tex'},
    {...options, folder: '..', leanFolder: 'Note', project: 'paper/lean', leanifyRevision: ''});
  for (const line of ['git clone https://github.com/Corrram/lean-verifications.git\ncd lean-verifications\ngit checkout ' + 'a'.repeat(40) + '\ncd paper/lean\nlake exe cache get\nlake build Note.Certified',
    '<code>Note/Article.lean</code>', '<code>../note.leanify.json</code>'])
    assert(html.includes(line), line);
  assert(!html.includes('vg-button') && !html.includes('sha256sum'));
});

test('quoted results are named as assumptions, and a build without a commit asks for none', () => {
  const quoted = {...report, claims: [...report.claims, {index: 3, sentence: 2, status: 'quoted', module: 'Papers.Demo.Source.Proofs'}],
    axioms: [...report.axioms, 'Papers.Demo.Source.Quoted.claim3']};
  const html = renderVerifyGuide(quoted, {...options, commit: ''});
  assert(html.includes('The quoted results') && html.includes('any axiom other than the ones listed'));
  assert(html.includes('Papers.Demo.Source.Quoted.claim3') && !html.includes('git checkout aaaa'));
});
