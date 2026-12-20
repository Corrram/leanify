// The pages of a certified article, written into one folder: the reader (`index.html`), the
// Lean version (`lean/`), the files of the article with the guide to checking the
// certificate (`verify/`), and the files they link to (the source, the report, the proofs,
// the figures). `reader/build.mjs` is the
// command for it; a site that publishes several articles calls `writeReaderPages` with its
// own addresses.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {guideName, leanifyLink, renderCompiledReader} from './reader.mjs';
import {proofFiles, proofsOf} from './proofs.mjs';
import {articleBlocks, lenient, parseArticle} from './article.mjs';
import {leanSections, leanText, renderLeanVersion, resultHeadings} from './lean-version.mjs';
import {renderVerifyGuide} from './verify-guide.mjs';
import {renderChanges} from './changes.mjs';
import {projectArchive, projectFiles} from './bundle.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
const posix = p => p.split(path.sep).join('/');
const stamp = bytes => createHash('sha256').update(bytes).digest('hex').slice(0, 10);

/** The files of the reader that a page loads, in the order of its stylesheets. */
export const readerAssets = ['katex/katex.min.css', 'standalone.css', 'reader.css', 'reader.js'];

/** The address of an asset with the digest of its contents, so that a browser never
    shows a new page with the stylesheet or the script of an old one. */
export function stamped(address, name) {
  const file = name.startsWith('katex/') ? path.join(here, '..', 'node_modules', 'katex', 'dist', name.slice(6)) : path.join(here, name);
  return fs.existsSync(file) ? `${address}?v=${stamp(fs.readFileSync(file))}` : address;
}

/** Copy the stylesheets, the script and the KaTeX fonts of the reader into `folder`
    (not KaTeX with `katex: false`, for a site that serves its own copy). */
export function copyReaderAssets(folder, {katex: withKatex = true} = {}) {
  fs.mkdirSync(folder, {recursive: true});
  for (const name of ['standalone.css', 'reader.css', 'reader.js']) fs.copyFileSync(path.join(here, name), path.join(folder, name));
  if (!withKatex) return;
  fs.mkdirSync(path.join(folder, 'katex'), {recursive: true});
  const katex = path.join(here, '..', 'node_modules', 'katex', 'dist');
  fs.copyFileSync(path.join(katex, 'katex.min.css'), path.join(folder, 'katex', 'katex.min.css'));
  fs.cpSync(path.join(katex, 'fonts'), path.join(folder, 'katex', 'fonts'), {recursive: true});
}

/**
 * Where an article is published, read from the Git repository it lies in: the address of
 * the repository (of `origin`, on GitHub), its folder, and the commit, if the folder of the
 * article has no change that is not committed. `{}` outside a repository.
 */
export function repositoryOf(texPath) {
  const dir = path.dirname(path.resolve(texPath));
  const git = (...args) => {
    try { return execFileSync('git', ['-C', dir, ...args], {encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore']}).trim(); }
    catch { return null; }
  };
  const top = git('rev-parse', '--show-toplevel');
  if (!top) return {};
  const remote = /github\.com[:/]([^/\s]+)\/([^/\s]+?)(?:\.git)?\/?$/.exec(git('remote', 'get-url', 'origin') ?? '');
  const clean = git('status', '--porcelain', '--', '.') === '';
  return {top: path.resolve(top), url: remote ? `https://github.com/${remote[1]}/${remote[2]}` : '', commit: clean ? git('rev-parse', 'HEAD') ?? '' : ''};
}

/** The day of a commit of the repository at `top` (`2026-01-31`), or `''`. */
function commitDay(top, commit) {
  if (!top || !/^[0-9a-f]{40}$/.test(commit ?? '')) return '';
  try { return execFileSync('git', ['-C', top, 'show', '-s', '--format=%cs', commit], {encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore']}).trim(); }
  catch { return ''; }
}

/** The folder of the Lake project of an article: the nearest folder above it with a
    lakefile, or the folder `lean` beside it (the project that `leanify init` makes). */
export function projectOf(texPath) {
  const dir = path.dirname(path.resolve(texPath));
  const has = d => fs.existsSync(path.join(d, 'lakefile.toml')) || fs.existsSync(path.join(d, 'lakefile.lean'));
  for (let d = dir; ; d = path.dirname(d)) {
    if (has(d)) return d;
    if (path.dirname(d) === d) break;
  }
  return has(path.join(dir, 'lean')) ? path.join(dir, 'lean') : '';
}

/**
 * Write the pages of the article `texPath` into `out`. The report `<article>.leanify.json`
 * that `#leanify_certify` wrote is read beside the article, and so are `<article>.bbl` and
 * `reader.json`, the settings of its reader: `title`, `sourceURL`, `sourceDate`, `marks` (the
 * article's own marking macros, `blankMarks` of `reader.mjs`) and `development` (folders of
 * the Lean development that its proofs hand over to, from the article's folder).
 *
 * Everything else has a default that suits one article on its own:
 * - `address(file, from)`: the address of a file of `out` (`''` the reader, `'lean/'`,
 *   `'verify/'`, a file name) as a page links it; `from` is the folder of the page that
 *   links (`''`, `'lean/'`, `'verify/'`). By default relative, with `index.html` written
 *   out, so that the pages also open from the file system.
 * - `asset(name, from)`: the address of a file of `readerAssets`. By default beside the
 *   reader (`copyReaderAssets(out)`). `icon` is the address of a page icon.
 * - `repository` (`{url, commit, top}`, by default `repositoryOf`): where the article is
 *   published. With it the places of the proofs link to their lines, and the page of the
 *   files (`verify/`) has the guide to checking the certificate; without an address that
 *   page lists the files, and says what the certificate does not cover.
 * - `proofs`: the Lean files of the proofs (by default `proofFiles`), or `false`.
 * - `home` (`{href, title}`), `declarationURL`, `intro`, `sourceName`: as for
 *   `renderCompiledReader`. `more` (`{href, label, note}`) are further files of the article,
 *   for the list of its files; `sourceURL`, if it is an address of the web, is where the
 *   article is published, and stands in that list too.
 * - `bibliography`, `config`, `figureURL`: the bibliography as text, the reader's
 *   configuration and the addresses of the figures, for a site that keeps them elsewhere.
 *   By default the figures are the browser images that the article includes: they are
 *   copied to `images/`.
 * - `shortTitle`: the title on the two pages beside the reader (by default `title`).
 * - `strict`: refuse what the reader does not render, in place of showing it as source.
 */
export function writeReaderPages({texPath, out, before, checks, notes, originalDate, related = [], meta, title, shortTitle, bibliography, config, figureURL, sourceURL, sourceDate,
    address = (file, from = '') => (from ? '../' : '') + (file === '' || file.endsWith('/') ? file + 'index.html' : file),
    asset = (name, from = '') => stamped((from ? '../' : '') + name, name), icon = '',
    repository = repositoryOf(texPath), proofs: proofList, development, home = '', more = [], declarationURL = () => null, intro, sourceName, strict = false}) {
  const dir = path.dirname(path.resolve(texPath));
  const articleName = path.basename(texPath), stem = articleName.replace(/\.tex$/, '');
  // (the offsets of the report count the text with LF line ends, as its pin does)
  const source = fs.readFileSync(texPath, 'utf8').replace(/\r\n/g, '\n');
  const reportPath = path.join(dir, stem + '.leanify.json');
  if (!fs.existsSync(reportPath)) throw new Error(`${reportPath} not found: build the module with #leanify_certify first`);
  const report = JSON.parse(fs.readFileSync(reportPath, 'utf8'));
  meta ??= fs.existsSync(path.join(dir, 'reader.json')) ? JSON.parse(fs.readFileSync(path.join(dir, 'reader.json'), 'utf8')) : {};
  bibliography ??= fs.existsSync(path.join(dir, stem + '.bbl')) ? fs.readFileSync(path.join(dir, stem + '.bbl'), 'utf8') : '';
  title ??= meta.title ?? source.match(/\\title\{([^}]*)\}/)?.[1] ?? articleName;
  shortTitle ??= title;
  config ??= {marks: meta.marks ?? {}};
  development ??= meta.development ?? [];

  // where the article lies: its repository, its Lake project, and its folders from there
  const top = repository.top ?? '';
  const project = projectOf(texPath);
  const from = (base, target) => posix(path.relative(base, target)) || '.';
  const leanSource = repository.url && repository.commit ? `${repository.url}/blob/${repository.commit}/` : '';
  sourceName ??= top ? from(top, path.join(dir, articleName)) : articleName;
  // what certified: the Leanify of the project's manifest and its Lean
  const root = project || top || dir;
  const manifest = path.join(root, 'lake-manifest.json');
  const leanify = fs.existsSync(manifest) ? JSON.parse(fs.readFileSync(manifest, 'utf8')).packages?.find(p => p.name === 'leanify')?.rev ?? '' : '';
  const toolchainFile = path.join(root, 'lean-toolchain');
  const toolchain = fs.existsSync(toolchainFile) ? fs.readFileSync(toolchainFile, 'utf8').trim() : '';

  // an author's article: what the reader does not render is shown as its source
  if (!strict) lenient(true);
  try {
    // the figures: the browser images that the article includes, copied beside the pages
    const copied = new Map();
    if (!figureURL) {
      let images = [];
      try { images = articleBlocks(parseArticle(source, bibliography, {referenceChoices: config.referenceChoices ?? {}})).filter(b => b.kind === 'figure').flatMap(b => b.images.map(i => i.image)); }
      catch { /* the reader itself reports what it cannot render */ }
      for (const image of images) {
        const file = path.resolve(dir, image);
        if (!/\.(png|jpe?g|svg|gif|webp)$/i.test(image) || !file.startsWith(dir + path.sep) || !fs.existsSync(file)) continue;
        const name = path.basename(file);
        if ([...copied].some(([other, n]) => n === name && other !== image)) throw new Error(`Two figures have the file name ${name}`);
        copied.set(image, name);
      }
      figureURL = image => copied.has(image) ? address('images/' + copied.get(image)) : image;
    }

    const files = proofList === false ? [] : proofList ?? proofFiles(texPath, report.namespace, {development});
    const proofs = proofsOf(report, files, {root: top});
    const hasProofs = Object.keys(proofs).length > 0;
    const proofsScript = `window.lmProofs = ${JSON.stringify(proofs).replaceAll('<', '\\u003c')};\n`;
    const guide = Boolean(repository.url);
    const reportMd = path.join(dir, stem + '.leanify.md');
    const assets = page => ({icon, styles: readerAssets.filter(n => n.endsWith('.css')).map(n => asset(n, page))});
    // (a relative address of `home` is that of the reader's folder)
    const to = typeof home === 'string' ? {href: home} : home ?? {};
    const homeAt = page => page && to.href && !/^(?:[a-z][a-z0-9+.-]*:|\/|#)/i.test(to.href) ? {...to, href: '../' + to.href} : to;
    // (the bar of a page: the article, and the page of its files and the guide)
    const bar = page => [page !== '' && {href: address('', page), label: 'Article'},
      ...(page === '' ? related : []),
      page === '' && {href: address('lean/'), label: 'Lean'},
      before !== undefined && {href: address('changes.html', page), label: 'Changes'},
      page !== 'verify/' && {href: address('verify/', page), label: guideName}, leanifyLink].filter(Boolean);

    const html = renderCompiledReader({
      title, source, bibliography, report, config, figureURL, sourceDate: sourceDate ?? meta.sourceDate ?? '',
      assets: {...assets(''), script: asset('reader.js', ''), proofs: hasProofs ? `${address('proofs.js')}?v=${stamp(proofsScript)}` : null},
      links: bar(''), home: homeAt(''), declarationURL, leanSource, sourceName, guide: address('verify/'), intro,
      built: {repository: repository.url ?? '', commit: repository.commit ?? '', date: repository.date ?? commitDay(top, repository.commit), toolchain, leanifyRevision: leanify},
    });

    fs.mkdirSync(path.join(out, 'lean'), {recursive: true});
    const changes = path.join(out, 'changes.html');
    if (before !== undefined) {
      fs.writeFileSync(changes, renderChanges({before, source, title, article: address(''), checks, notes,
        bibliography, config, figureURL, originalDate, sourceDate: sourceDate ?? meta.sourceDate,
        styles: ['katex/katex.min.css', 'standalone.css'].map(name => asset(name, ''))}));
    } else if (fs.existsSync(changes) && fs.readFileSync(changes, 'utf8').includes('<strong>Leanify / Source changes</strong>')) {
      fs.rmSync(changes);
    }
    fs.writeFileSync(path.join(out, 'index.html'), html);
    // (a script, not JSON to fetch: the page also opens from the file system)
    if (hasProofs) fs.writeFileSync(path.join(out, 'proofs.js'), proofsScript);
    else fs.rmSync(path.join(out, 'proofs.js'), {force: true});
    fs.copyFileSync(texPath, path.join(out, articleName));
    fs.copyFileSync(reportPath, path.join(out, stem + '.leanify.json'));
    if (fs.existsSync(reportMd)) fs.copyFileSync(reportMd, path.join(out, stem + '.leanify.md'));
    if (copied.size) fs.mkdirSync(path.join(out, 'images'), {recursive: true});
    for (const [image, name] of copied) fs.copyFileSync(path.resolve(dir, image), path.join(out, 'images', name));

    // The Lean version: all definitions and claims as Lean states them, as a page and as one file.
    const sections = leanSections(report, {proofs, headings: resultHeadings(html, report)});
    const leanFolder = files.length ? path.dirname(path.resolve(files[0])) : dir;
    const folderShown = top ? from(top, leanFolder) : '';
    // (the page shows the file: both are made from the same title, folder and address)
    const leanFile = {title: shortTitle, folder: folderShown, sourceURL: leanSource && folderShown ? leanSource.replace('/blob/', '/tree/') + folderShown : ''};
    fs.writeFileSync(path.join(out, 'lean', 'index.html'), renderLeanVersion(report, sections, {
      ...leanFile, sourceName, reader: address('', 'lean/'), home: homeAt('lean/'), leanSource,
      download: address(`lean/${stem}.lean`, 'lean/'), assets: assets('lean/'), links: bar('lean/')}));
    fs.writeFileSync(path.join(out, 'lean', stem + '.lean'), leanText(report, sections, leanFile));

    // The files of the article, and the reader's guide: how to have Lean check the
    // certificate on one's own machine.
    {
      const published = sourceURL ?? meta.sourceURL ?? '';
      const articleFiles = [
        {href: address(articleName, 'verify/'), label: articleName},
        {href: address(`lean/${stem}.lean`, 'verify/'), label: `${stem}.lean (all statements)`},
        ...(fs.existsSync(reportMd) ? [{href: address(stem + '.leanify.md', 'verify/'), label: stem + '.leanify.md'}] : []),
        {href: address(stem + '.leanify.json', 'verify/'), label: stem + '.leanify.json'},
        ...(leanFile.sourceURL ? [{href: leanFile.sourceURL, label: 'the folder in the repository'}] : []),
        // (where the article is published, unless that is its repository)
        ...(/^https?:\/\//.test(published) && !(repository.url && published.startsWith(repository.url)) ? [{href: published, label: 'the published article'}] : []),
        ...more,
      ];
      // The archive: the article's files as a Lake project of their own.
      const bundleName = report.namespace.split('.').filter(part => part !== 'Source').pop() || stem;
      const bundled = projectFiles(root, `${report.namespace}.Certified`, dir);
      let bundle = null;
      if (bundled) {
        const archive = projectArchive(root, bundled, bundleName);
        fs.writeFileSync(path.join(out, bundleName + '.zip'), archive);
        bundle = {href: address(bundleName + '.zip', 'verify/'), name: bundleName, files: bundled.length, bytes: archive.length};
      }
      fs.mkdirSync(path.join(out, 'verify'), {recursive: true});
      fs.writeFileSync(path.join(out, 'verify', 'index.html'), renderVerifyGuide(report, {
        title: shortTitle, articleName, folder: from(root, dir), leanFolder: from(root, leanFolder), project: top ? from(top, root) : '',
        reader: address('', 'verify/'), home: homeAt('verify/'), leanVersion: address('lean/', 'verify/'), files: articleFiles, bundle,
        repository: repository.url ?? '', commit: repository.commit ?? '', toolchain, leanifyRevision: leanify,
        // (of the report with LF line ends, as the build writes it and the archive has it)
        reportHash: createHash('sha256').update(fs.readFileSync(reportPath, 'utf8').replace(/\r\n/g, '\n')).digest('hex'),
        assets: assets('verify/'), links: bar('verify/')}));
    }

    return {report, proofs, files, html, skipped: [...new Set(lenient.skipped)], guide};
  } finally {
    if (!strict) lenient(false);
  }
}
