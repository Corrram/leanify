#!/usr/bin/env node
// Build the pages of a certified article:
//
//   node reader/build.mjs path/to/article.tex [--bbl article.bbl] [--title "…"] [--out dir] [--home URL]
//       [--proofs FILE.lean,FILE.lean | --no-proofs] [--repository URL] [--commit SHA] [--no-guide]
//
// reads `article.tex` and the report `article.leanify.json` that `#leanify_certify` wrote
// next to it, and writes into `dir` (default `article-reader/` next to the article):
//
//   index.html    the reader: the article rendered from its source, with the status of
//                 every sentence, the index of its results, and for each result its Lean
//                 statement and proof;
//   lean/         the Lean version: every definition and claim as Lean states it, as a
//                 page and as one file;
//   verify/       the files of the article, and the guide to checking the certificate on
//                 one's own machine,
//
// with their stylesheets, script and KaTeX fonts. Nothing in the pages is written by hand.
// `--home` makes the name in the bar a link back to a page of yours. The Lean proofs are
// read from `Proofs.lean` of the article's project and the files beside it (or from
// `--proofs`). The guide and the links to the lines of the proofs need the address of the
// repository and the commit: they are those of the Git repository of the article (its
// remote `origin` on GitHub), or `--repository` and `--commit`; without an address
// `verify/` lists the files and has no guide. `reader.json` beside the article holds the settings that stay
// with it (`reader/pages.mjs`).
import fs from 'node:fs';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {copyReaderAssets, repositoryOf, writeReaderPages} from './pages.mjs';
import {renderChanges} from './changes.mjs';

const args = process.argv.slice(2);
const flags = new Set(['--no-proofs', '--no-guide', '--strict', '--changes-only']);
const option = name => {
  const i = args.indexOf(name);
  return i >= 0 ? args[i + 1] : undefined;
};
const texPath = args.find((a, i) => !a.startsWith('--') && (i === 0 || !args[i - 1].startsWith('--') || flags.has(args[i - 1])));
const changesOnly = args.includes('--changes-only');
const original = option('--original');
const reasons = option('--reasons');
if (!texPath || ((changesOnly || args.includes('--original') || reasons) && (!original || original.startsWith('--'))) ||
    (args.includes('--reasons') && (!reasons || reasons.startsWith('--')))) {
  console.error('usage: node reader/build.mjs ARTICLE.tex [--original FILE.tex [--changes-only] [--reasons FILE.json] [--vocab FIELDS]] [--bbl FILE.bbl] [--title TITLE] [--date YYYY-MM-DD] [--out DIR] [--home URL] [--proofs FILES | --no-proofs] [--repository URL] [--commit SHA] [--no-guide] [--strict]');
  process.exit(2);
}
const strict = args.includes('--strict');
const out = option('--out') ?? path.join(path.dirname(texPath), 'article-reader');
const before = original ? fs.readFileSync(original, 'utf8') : undefined;
const fileDay = file => fs.statSync(file).mtime.toISOString().slice(0, 10);
const originalDate = original && !strict ? fileDay(original) : '';
const sourceDate = option('--date') ?? (strict ? '' : fileDay(texPath));
const notes = reasons ? JSON.parse(fs.readFileSync(reasons, 'utf8')) : undefined;
function check(file) {
  const args = ['check', file, '--json'];
  if (option('--vocab')) args.push('--vocab', option('--vocab'));
  const result = spawnSync(process.env.LEANIFY_REVIEW_CHECKER, args, {encoding: 'utf8', maxBuffer: 64 * 1024 * 1024});
  try {
    if (![0, 1].includes(result.status)) throw result.error ?? new Error(result.stderr);
    const data = JSON.parse(result.stdout);
    const local = s => s.file && path.resolve(s.file) === path.resolve(file);
    return {findings: data.findings.filter(local), sentences: data.sentences.filter(local)};
  } catch (e) {
    console.warn(`No checker evidence for ${file}: ${e.message}`);
  }
}
const checks = original && process.env.LEANIFY_REVIEW_CHECKER ? {before: check(original), after: check(texPath)} : undefined;
if (changesOnly) {
  const bbl = option('--bbl') ?? texPath.replace(/\.tex$/, '.bbl');
  const meta = path.join(path.dirname(texPath), 'reader.json');
  const html = renderChanges({before, source: fs.readFileSync(texPath, 'utf8'), checks, notes, originalDate, sourceDate,
    bibliography: fs.existsSync(bbl) ? fs.readFileSync(bbl, 'utf8') : '',
    config: {marks: fs.existsSync(meta) ? JSON.parse(fs.readFileSync(meta, 'utf8')).marks : undefined},
    styles: ['katex/katex.min.css', 'standalone.css'], title: option('--title') ?? path.basename(texPath)});
  copyReaderAssets(out);
  fs.writeFileSync(path.join(out, 'changes.html'), html);
  console.log('wrote ' + path.join(out, 'changes.html'));
  process.exit(0);
}
const found = repositoryOf(texPath);
const repository = args.includes('--no-guide') ? {top: found.top}
  : {...found, ...(option('--repository') ? {url: option('--repository').replace(/(?:\.git)?\/?$/, '')} : {}), ...(option('--commit') ? {commit: option('--commit')} : {})};
let pages;
try {
  pages = writeReaderPages({
    texPath, out, strict, repository, before, checks, notes, originalDate,
    title: option('--title'),
    bibliography: option('--bbl') && fs.existsSync(option('--bbl')) ? fs.readFileSync(option('--bbl'), 'utf8') : undefined,
    // `\today` is the day of the last change of the file (`--strict` leaves it out)
    sourceURL: path.basename(texPath), sourceDate,
    proofs: args.includes('--no-proofs') ? false : option('--proofs') ? option('--proofs').split(',') : undefined,
    home: option('--home') ?? '',
  });
} catch (e) {
  if (!/not found: build the module/.test(e.message)) throw e;
  console.error(e.message);
  process.exit(1);
}
copyReaderAssets(out);
if (pages.skipped.length) console.warn(`shown as source, not rendered: ${pages.skipped.join(', ')}`);
const n = Object.keys(pages.proofs).length;
console.log(`wrote ${path.join(out, 'index.html')}, lean/ and verify/` + (original ? ' and changes.html' : '') + (pages.guide ? '' : ' (without the guide: the article has no repository)') +
  (n ? ` (with ${n} Lean declarations of ${pages.files.map(f => path.basename(f)).join(', ')})` : ''));
