// The files of one article as a Lake project of their own (`<name>.zip`, beside the
// reader): the article, its Lean files and every file of the project that they import,
// with the project's lakefile, manifest and toolchain. A reader who wants to have Lean
// check the certificate needs these files and no other of the repository.
import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';

const posix = p => p.split(path.sep).join('/');

/** The files of the project `root` that the module `target` imports, itself included
    (paths from `root`, sorted). A module of a package is no file of the project. */
export function importClosure(root, target) {
  const fileOf = module => path.join(root, ...module.split('.')) + '.lean';
  const seen = new Set(), todo = [target];
  while (todo.length) {
    const module = todo.pop(), file = fileOf(module);
    if (seen.has(module) || !fs.existsSync(file)) continue;
    seen.add(module);
    // (the imports are the first commands of a file, after comments)
    for (const m of fs.readFileSync(file, 'utf8').matchAll(/^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»'!?]+)/gm)) todo.push(m[1]);
  }
  return [...seen].map(m => posix(path.relative(root, fileOf(m)))).sort();
}

const crcTable = Array.from({length: 256}, (_, n) => { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; return c >>> 0; });
const crc32 = bytes => { let c = 0xffffffff; for (const b of bytes) c = crcTable[(c ^ b) & 0xff] ^ (c >>> 8); return (c ^ 0xffffffff) >>> 0; };

/** A zip archive of `entries` (`{name, bytes}`), the same bytes for the same entries. */
export function zip(entries) {
  const parts = [], central = [];
  let offset = 0;
  // (one fixed time for every file: 1 January 2000)
  const time = 0, date = (20 << 9) | (1 << 5) | 1;
  for (const {name, bytes} of [...entries].sort((a, b) => a.name < b.name ? -1 : a.name > b.name ? 1 : 0)) {
    const file = Buffer.from(name, 'utf8'), packed = zlib.deflateRawSync(bytes, {level: 9});
    const head = Buffer.alloc(26);
    head.writeUInt16LE(20, 0); head.writeUInt16LE(0x0800, 2); head.writeUInt16LE(8, 4); head.writeUInt16LE(time, 6); head.writeUInt16LE(date, 8);
    head.writeUInt32LE(crc32(bytes), 10); head.writeUInt32LE(packed.length, 14); head.writeUInt32LE(bytes.length, 18); head.writeUInt16LE(file.length, 22); head.writeUInt16LE(0, 24);
    const local = Buffer.concat([Buffer.from([0x50, 0x4b, 3, 4]), head, file, packed]);
    const entry = Buffer.alloc(46);
    entry.writeUInt32LE(0x02014b50, 0); entry.writeUInt16LE(20, 4); head.copy(entry, 6); entry.writeUInt32LE(offset, 42);
    central.push(Buffer.concat([entry, file]));
    parts.push(local);
    offset += local.length;
  }
  const directory = Buffer.concat(central), end = Buffer.alloc(22);
  end.writeUInt32LE(0x06054b50, 0); end.writeUInt16LE(central.length, 8); end.writeUInt16LE(central.length, 10);
  end.writeUInt32LE(directory.length, 12); end.writeUInt32LE(offset, 16);
  return Buffer.concat([...parts, directory, end]);
}

/**
 * The project of an article: the files that `target` (its module `Certified`) imports,
 * the article's folder `folder` without its subfolders' other contents (the source, the
 * reports, the README), and the files that make `root` a Lake project. Paths from
 * `root`. Null if `root` is no Lake project or the module has no file there.
 */
export function projectFiles(root, target, folder) {
  const lean = importClosure(root, target);
  const lake = ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain', 'LICENSE'].filter(f => fs.existsSync(path.join(root, f)));
  if (!lean.length || !lake.some(f => f.startsWith('lakefile'))) return null;
  const beside = fs.readdirSync(folder, {withFileTypes: true}).filter(e => e.isFile() && /\.(tex|bbl|bib|md|json|lean|sty|cls)$/.test(e.name))
    .map(e => posix(path.relative(root, path.join(folder, e.name))));
  return [...new Set([...lake, ...lean, ...beside])].sort();
}

/** The archive of these files of `root`, in a folder `name`, with text files as the
    repository has them (line ends LF). */
export function projectArchive(root, files, name) {
  const text = /\.(lean|tex|bbl|bib|md|json|toml|sty|cls)$|^lean-toolchain$|^LICENSE$/;
  return zip(files.map(f => {
    const bytes = fs.readFileSync(path.join(root, f));
    return {name: `${name}/${f}`, bytes: text.test(f) ? Buffer.from(bytes.toString('utf8').replace(/\r\n/g, '\n'), 'utf8') : bytes};
  }));
}
