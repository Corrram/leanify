// Both examples use the checked-in reports. A changed manuscript requires review of the reasons.
import fs from 'node:fs';
import {copyReaderAssets, writeReaderPages} from './pages.mjs';

const draft = 'tests/Refuted/article.tex';
const revisions = [
  {folder: 'refuted', texPath: draft, related: [
    {href: '../note/changes.html#review-6', label: 'Correction'},
    {href: '../note/index.html', label: 'Verified note'}]},
  {folder: 'note', texPath: 'examples/Demo/article.tex', related: [{href: '../refuted/index.html', label: 'Draft'}],
    before: fs.readFileSync(draft, 'utf8'),
    notes: {
      original: 'fnv1a64:c2779501372b9319', edited: 'fnv1a64:710f4157caa9adce',
      reasons: [
        'Editorial cut. The shorter note goes straight to the example. Leanify does not require removing an abstract.',
        'Editorial cut. The question about the rectangle already introduces the problem.',
        'Layout only. The introduction now runs as one paragraph.',
        'Editorial cut. The short note omits the preview of the argument.',
        'Editorial cut. The reader already explains the verification process and lists the sections.',
        'Mathematical correction. At x = 1 the sum equals 2. The strict bound is false, so the corrected theorem allows equality. Both sentences parse.'
      ]
    }}
];
for (const {folder, ...options} of revisions) {
  const out = 'docs/demo/' + folder;
  writeReaderPages({...options, out, home: '../index.html'});
  copyReaderAssets(out);
}
