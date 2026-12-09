#!/usr/bin/env python3
"""Work lists for agents, from the ledger: the open rows grouped by how they are said.

  python3 scripts/agents/lists.py            writes mathlib-gap/agents/lists/<group>.tsv (open rows, by uses)
  python3 scripts/agents/lists.py --blocked  also writes blocked-<family>.tsv from .mathlib-gap/blocked.tsv

A group is the set of devices of a row's `needs` (`via:map(...)` -> `map`), `direct` when it needs none.
The lists are derived data (ignored by git): regenerate them after each refresh of the ledger.
"""
import collections, csv, os, re, sys

ROOT = os.environ.get('LEANIFY_ROOT') or os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, 'mathlib-gap', 'agents', 'lists')
csv.field_size_limit(10 ** 9)


def devs(r):
    # (a device's name can have spaces: `via:short complex(CategoryTheory.ShortComplex)`)
    return sorted(set(re.findall(r'via:([^(]+)\(', r['needs'])))


def write(name, hdr, cols, rows):
    rows.sort(key=lambda r: -int(r['uses'] or 0))
    with open(os.path.join(OUT, name), 'w', encoding='utf-8') as f:
        f.write(hdr)
        for r in rows:
            f.write('\t'.join(r[c] for c in cols) + '\n')


def main():
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(ROOT, 'mathlib-gap', 'ledger.tsv')
    hdr = open(path, encoding='utf-8').readline()
    cols = hdr.rstrip('\n').split('\t')
    rows = list(csv.DictReader(open(path, encoding='utf-8'), delimiter='\t'))
    groups = collections.defaultdict(list)
    for r in rows:
        if r['status'] == 'open':
            groups['+'.join(devs(r)).replace(' ', '_') or 'direct'].append(r)
    for g, rs in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        write(g + '.tsv', hdr, cols, rs)
        print(f'{g:40s} {len(rs):6d} rows, {sum(1 for r in rs if int(r["uses"] or 0) >= 10):5d} with 10 or more uses')
    if '--blocked' in sys.argv:
        bp = os.path.join(ROOT, '.mathlib-gap', 'blocked.tsv')
        bh = open(bp, encoding='utf-8').readline()
        bcols = bh.rstrip('\n').split('\t')
        brows = list(csv.DictReader(open(bp, encoding='utf-8'), delimiter='\t'))
        heads = collections.Counter(h for r in brows for h in set(re.sub(r'via:[^(]+\([^)]*\)', ' ', r['needs']).split()))
        with open(os.path.join(OUT, 'blocked-heads.tsv'), 'w', encoding='utf-8') as f:
            f.write('head\trows\n')
            for h, n in heads.most_common():
                f.write(f'{h}\t{n}\n')
        print('blocked heads:', len(heads), '(mathlib-gap/agents/lists/blocked-heads.tsv)')


if __name__ == '__main__':
    main()
