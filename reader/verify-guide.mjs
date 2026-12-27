// The files of an article and the reader's guide to its certificate (`verify/`, beside the
// reader): where the source, the Lean statements and the reports are, how to have Lean
// check the certificate on one's own machine, what a success says, and what it does not
// cover. Every command and every number on the page is that of the article: they come
// from its report and from the commit that is published.
import {createHash} from 'node:crypto';
import {brandHTML, guideName} from './reader.mjs';

const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[c]));
const n = (k, word, many = word + 's') => `${k} ${k === 1 ? word : many}`;

/** The id that `git hash-object` prints for a file with these bytes. */
export const gitBlobId = bytes => createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex');

/** Whether the certificate takes a definition as well defined, without a proof (its justification is an axiom). */
const isAssumed = d => String(d.justification ?? '').includes('.Assumed.wellDefined');

/** What the report says in numbers: the lines a reader compares with the build's summary. */
export function certificateFacts(report) {
  const count = status => report.claims.filter(c => c.status === status).length;
  const sentences = report.sentences.length;
  return {
    claims: report.claims.length, text: count('text'), companion: count('companion'), quoted: count('quoted'),
    refuted: count('refuted'), unverified: count('unverified'),
    definitions: report.definitions.length, defined: report.definitions.filter(d => d.justification && !d.undefined && !isAssumed(d)).length,
    assumed: report.definitions.filter(isAssumed).length,
    sentences, read: report.sentences.filter(s => s.outcome === 'compiled').length, failed: report.sentences.filter(s => s.outcome === 'failed').length,
    axioms: report.axioms ?? [], given: report.notDefined ?? [],
  };
}

/** A claim to look at in Lean: the first proved claim of a result, or else the first proved claim. */
export function sampleClaim(report) {
  const proved = report.claims.filter(c => c.status === 'text' || c.status === 'companion');
  const inResult = c => { const s = report.sentences[c.sentence]; return s && s.label && !['text', 'proof'].includes(s.environment); };
  return proved.find(inResult) ?? proved[0] ?? null;
}

/** A number of bytes as a reader says it. */
const size = bytes => bytes < 1e6 ? `${Math.max(1, Math.round(bytes / 1000))} kB` : `${(bytes / 1e6).toFixed(1)} MB`;

/**
 * The page: one archive with the files, and the two things a reader can have Lean do with
 * them. `repository` is the address of the repository and `commit` the published commit.
 * `bundle` (`{href, name, files, bytes}`) is the archive of the article's Lake project
 * (`bundle.mjs`), unpacked into a folder `name`; without it the commands take the
 * repository. The commands run in the folder of the Lake project: `project` is that
 * folder in the repository (empty: the repository itself), and `folder` (of the article)
 * and `leanFolder` (of its Lean files, by default the same) are given from there.
 * `toolchain` is the contents of `lean-toolchain`, `leanifyRevision` the pinned
 * revision of Leanify; `reportHash` is the SHA-256 of the report `<article>.leanify.json`
 * that the pages are made from, and `reader`, `articleURL` and `leanVersion` are the
 * addresses of the article's pages. `files` (`{href, label}`) are single files, for one
 * line of links. Without `repository` and `bundle` (an article that is not published)
 * the page has the files and what the certificate does not cover, and no commands.
 */
export function renderVerifyGuide(report, {title, articleName = String(report.article ?? 'article.tex').split('/').pop(), folder = '.', leanFolder = folder, project = '',
    reader, home = '', leanVersion, repository, commit = '', toolchain = '', leanifyRevision = '', leanifyRepository = 'https://github.com/Corrram/leanify',
    bundle = null, reportHash = '', files = [], assets, links = []}) {
  const f = certificateFacts(report);
  const ns = report.namespace;
  const target = `${ns}.Certified`;
  const inFolder = (dir, name) => dir && dir !== '.' ? `${dir}/${name}` : name;
  const stem = articleName.replace(/\.tex$/, '');
  const reportFile = inFolder(folder, stem + '.leanify.json');
  const standard = ['propext', 'Classical.choice', 'Quot.sound'];
  const extra = f.axioms.filter(a => !standard.includes(a));
  const code = text => `<pre class="lm-code"><code>${esc(text)}</code></pre>`;
  const sample = sampleClaim(report);
  const proved = f.text + f.companion;
  const short = rev => esc(String(rev).slice(0, 7));
  const stampLine = [
    `Leanify ${esc(report.leanify)}${leanifyRevision ? ` (<a href="${esc(leanifyRepository)}/tree/${esc(leanifyRevision)}" rel="noopener"><code>${short(leanifyRevision)}</code></a>)` : ''}`,
    toolchain ? `Lean ${esc(toolchain.replace(/^.*:/, ''))}` : '',
    repository && commit ? `commit <a href="${esc(repository)}/tree/${esc(commit)}" rel="noopener"><code>${short(commit)}</code></a>` : '',
    `pin of the article’s text <code>${esc(report.sourceHash)}</code>`,
  ].filter(Boolean).join(' · ');
  const single = files.length ? `<p class="lm-small vg-single">Single files: ${files.map(l => `<a href="${esc(l.href)}"${/^https?:/.test(l.href) ? ' rel="noopener"' : ''}>${esc(l.label)}</a>`).join(' · ')}</p>` : '';
  const notCovered = [
    `<strong>Whether a reading is the right one.</strong> Lean checks that each statement is proved, not that it says what the printed sentence means. That is for you to judge, with the reading beside every sentence of the <a href="${esc(reader)}">article page</a>.`,
    `<strong>The sentences that Leanify does not read.</strong> It reads ${f.read} of the ${n(f.sentences, 'sentence')}${f.failed ? ` (${f.failed} more did not compile)` : ''}. The others, among them most sentences of the printed proofs, are not checked: the Lean proofs need not follow the printed ones.`,
    f.quoted ? `<strong>The quoted results.</strong> ${n(f.quoted, 'claim')} ${f.quoted === 1 ? 'is' : 'are'} quoted from the literature and assumed.` : '',
    f.given.length ? `<strong>Notions taken as given:</strong> ${f.given.map(esc).join(', ')}.` : '',
  ].filter(Boolean);
  const limits = `<details class="vg-limits"><summary>What this does not check</summary><ul>${notCovered.map(line => `<li>${line}</li>`).join('')}</ul></details>`;
  const head = `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>${esc(title)} · ${guideName} · Leanify</title>
${assets.icon ? `<link rel="icon" href="${esc(assets.icon)}" type="image/svg+xml">` : ''}${assets.styles.map(href => `<link rel="stylesheet" href="${esc(href)}">`).join('')}</head>
<body class="lm-compiled lv-page vg-page"><a class="lm-skip" href="#vg-main">Skip to the guide</a>
<header class="lm-bar">${brandHTML(home)}<span class="lm-title">${esc(title)}: source files and verification</span>
<nav class="lm-links">${links.map(l => `<a href="${esc(l.href)}">${esc(l.label)}</a>`).join('')}</nav></header>
<main id="vg-main" class="lv-main vg-main" tabindex="-1">`;
  const download = bundle ? `<p class="vg-download"><a class="vg-button" href="${esc(bundle.href)}" download>Download ${esc(bundle.name)}.zip</a> <span class="lm-small">${n(bundle.files, 'file')}, ${size(bundle.bytes)}: the article, its Lean files and proofs, and the settings of the Lean project. Nothing else of the repository is needed.</span></p>` : '';
  // an article that is not published: its files, and what the certificate does not cover
  if (!repository && !bundle) return `${head}
<section class="lm-summary"><h1>${guideName}</h1>
<p class="lm-small">${stampLine}</p>
${single}</section>
${limits}
</main></body></html>`;

  const get = bundle
    ? `unzip ${bundle.name}.zip
cd ${bundle.name}`
    : `git clone ${repository}.git
cd ${repository.split('/').pop()}${commit ? `
git checkout ${commit}` : ''}${project && project !== '.' ? `
cd ${project}` : ''}`;
  const summary = `${f.claims} claims: ${f.text} derived in the text from their citations, ${f.companion} justified by companion proofs, ${f.refuted} refuted, ${f.unverified} unverified […]; ${f.defined} definitions well defined${f.assumed ? `, ${f.assumed} assumed to be` : ''}. Axioms: [${f.axioms.join(', ')}]`;
  return `${head}
<section class="lm-summary"><h1>${guideName}</h1>
<p>The <a href="${esc(reader)}">article page</a> says that Lean has proved ${proved} of the ${n(f.claims, 'claim')} that Leanify reads in this article. Here is how to check that on your own machine.</p>
${download}
<p class="lm-small">${stampLine}</p>
${single}</section>

<section class="vg-step"><h2><span class="vg-n">1</span>Build it</h2>
<p>Install <a href="https://github.com/leanprover/elan" rel="noopener">elan</a>, the installer of Lean${bundle ? '' : ', and <a href="https://git-scm.com/" rel="noopener">Git</a>'}. Then:</p>
${code(`${get}
lake exe cache get
lake build ${target}`)}
<p class="lm-small">${bundle ? 'On Windows, <code>tar -xf</code> unpacks the archive. ' : ''}<code>lake exe cache get</code> downloads Mathlib in compiled form (a few gigabytes). The build takes several minutes on a fast machine. Lines that begin with <code>Error in Linarith</code> are notes of a tactic that went on, not errors.</p></section>

<section class="vg-step"><h2><span class="vg-n">2</span>Check that every proof compiles</h2>
<p>The build ends with <code>Build completed successfully</code>, and before that it prints the certificate:</p>
${code(summary)}
<p><strong>${f.unverified} unverified</strong> is what matters: every claim has a proof that Lean’s kernel accepted. A wrong proof stops the build, a proof with a gap (<code>sorry</code>) counts as unverified, and any axiom other than ${extra.length ? 'the ones listed' : 'the three standard axioms of Lean'} stops the build.</p></section>

<section class="vg-step"><h2><span class="vg-n">3</span>Check that the statements are Leanify’s reading of the text</h2>
<p>No Lean statement is written by hand. <code>${esc(inFolder(leanFolder, 'Article.lean'))}</code> is one command that has Leanify compile <code>${esc(articleName)}</code> into the statements <code>claim0</code>, <code>claim1</code>, … during the build, and <code>Compiled.lean</code> stops the build if the text is not the one with the pin <code>${esc(report.sourceHash)}</code>. So the build of step 1 has already translated the article again and checked the proofs against that translation.</p>
<p>To see the translation, the build writes it to <code>${esc(reportFile)}</code>: every sentence with its reading and its Lean statement. These pages are made from that file${reportHash ? `. Yours is the same if its SHA-256 is <code>${esc(reportHash)}</code>:</p>
${code(`sha256sum ${reportFile}`)}
<p class="lm-small">On Windows: <code>certutil -hashfile ${esc(reportFile.replaceAll('/', '\\'))} SHA256</code>.</p>` : '.</p>'}
<p>Then read the statements where you like: beside each sentence on the <a href="${esc(reader)}">article page</a>, all on one page in the <a href="${esc(leanVersion)}">Lean version</a>${sample ? `, or from Lean itself. Save these lines as <code>Check.lean</code> in the project’s folder and run <code>lake env lean Check.lean</code>:</p>
${code(`import ${target}

#print ${ns}.claim${sample.index}
#check ${ns}.verified${sample.index}
#print axioms ${ns}.certificate`)}
<p class="lm-small">The first answer is the statement read from <a href="${esc(reader)}#sentence-${sample.sentence + 1}">sentence ${sample.sentence + 1}</a>, the second says that it is proved, the third lists the axioms of the whole certificate.</p>` : '.</p>'}</section>

${limits}
</main></body></html>`;
}
