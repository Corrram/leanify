#!/usr/bin/env python3
"""Work lists for unblocking: the blocked rows grouped by the type that blocks them.

  python scripts/agents/unblock.py     writes mathlib-gap/agents/lists/unblock-*.tsv and prints the stages

Reads `.mathlib-gap/blocked.tsv` and `.mathlib-gap/mathlib.jsonl` (`python scripts/mathlib_gap.py` writes them).
A *head* is a type that a blocked row needs and the reader does not read. Each head gets a kind (how it could be
said), a stage (when it is worked on) and a team (who works on it); a row belongs to the last stage of its heads.
The plan that uses the lists is mathlib-gap/agents/UNBLOCK_PLAN.md. The lists are derived data (ignored by git).
"""
import collections, csv, json, os, re, sys

ROOT = os.environ.get('LEANIFY_ROOT') or os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import mathlib_gap as G  # noqa: E402

OUT = os.path.join(ROOT, 'mathlib-gap', 'agents', 'lists')
csv.field_size_limit(10 ** 9)
MIN_ROWS = 10   # a head that blocks fewer rows is left to the tail
HOT = 10        # a row that Mathlib uses this often is worked on; the others are screened

# Lean's data structures and encodings: no article states them. Their rows are proposed as `skip`.
PROGRAMMING = re.compile(
    r"Ordnode|Num$|PosNum|ZNum|Stream'|Computation|WSeq|TypeVec|PFunctor|QPF|Turing|^Bool$|^PUnit$|^PEmpty$|^PProd$"
    r"|^Unit$|^Empty$|^PSum$|^PLift$|String|^Char$|^Array$|^UInt|^Ordering$|^Coe|^Trans$|^Std\.|^Trunc$|^Shrink$|^Erased$"
    r"|^Part$|^Thunk$|^Lean\.|DList|RBNode|Nat\.Partrec|Encodable|Primcodable|_private")
PROGRAMMING_MODULES = ('.Computability', 'Data.Ordmap', 'Data.Num', 'Data.Seq', 'Data.PFunctor', 'Data.QPF',
                       'Data.TypeVec')
INDEX_CATEGORY = re.compile(r"Walking|\.Discrete$|LocallyDiscrete$|WidePullbackShape|WidePushoutShape"
                            r"|MulticospanShape|MultispanShape|\.Pairwise$")
# Bundled maps outside category theory: said by the map with a property, as the devices `map` and `bijection` do.
MAP_LIKE = re.compile(r"(Hom|Map|Equiv|Iso|Embedding|Homeomorph|Diffeomorph|Isometry)(?![a-z])\w*$")
# Data that says that a property holds: said by the property (`Nonempty …`), as the device `limit` does.
PROOF_DATA = re.compile(r"^Is[A-Z]|FullyFaithful|RepresentableBy|GaloisInsertion|GaloisCoinsertion|Homotopy$|Splitting"
                        r"|IsBilimit|Cone$|Cocone$|Fan$|Cofan$|Fork$|Cofork$|Bicone$|HomologyData|LimitCone|ColimitCocone")
PROPS = {'Eq', 'LE.le', 'LT.lt', 'Membership.mem', 'Ne', 'And', 'Or', 'Iff', 'Not', 'Exists'}

TEAMS = {
    'A algebra, number theory, linear algebra': ('Algebra', 'RingTheory', 'NumberTheory', 'FieldTheory', 'GroupTheory',
                                                 'RepresentationTheory', 'LinearAlgebra'),
    'B topology, geometry, analysis, measure': ('Topology', 'Geometry', 'Analysis', 'MeasureTheory', 'Probability',
                                                'Dynamics', 'Condensed', 'InformationTheory'),
    'C combinatorics, order, logic, sets': ('Combinatorics', 'Order', 'Data', 'Computability', 'ModelTheory',
                                            'SetTheory', 'Logic', 'Basic', 'Core'),
}
TEAM_D = 'D categories, limits, monoidal'
TEAM_E = 'E homological algebra, simplicial sets'
TEAM_F = 'F concrete categories, sites, algebraic geometry'


def read(path):
    with open(path, encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def mechanism(h, M):
    """How the type is built: decides the round in which it can be added."""
    r = M.get(h)
    if h in PROPS:
        return 'proof'
    if r is None:
        return 'core'
    sh = r['shape']
    if 'error' in sh:
        return 'core'
    if sh.get('result') == ['Prop']:
        return 'proof'
    if r['kind'] == 'class':
        return 'class'
    if r.get('projOf'):
        return 'field'
    args = sh.get('args', [])
    expl = [set(a) for a in args if a != 'hyp']
    if not expl:
        return 'closed'
    if all(a <= {'Type', 'Sort'} for a in expl) and 'hyp' not in args:
        return 'of types' if len(expl) <= 2 else 'of three types'
    if all(a <= {'Type', 'Sort'} | G.READABLE | set(G.DEVICE_OF) for a in expl):
        return 'of objects'
    return 'of unread objects'


def kind(h, M):
    r = M.get(h)
    mod = r['module'] if r else ''
    last = h.rsplit('.', 1)[-1]
    if PROGRAMMING.search(h) or any(m in mod for m in PROGRAMMING_MODULES):
        return 'programming'
    if INDEX_CATEGORY.search(h):
        return 'index category'
    if MAP_LIKE.search(last) and not h.startswith('CategoryTheory'):
        return 'map'
    if PROOF_DATA.search(last) and (h.startswith('CategoryTheory') or not re.search(r"Cone$|Fan$", last)):
        return 'proof data'
    if mechanism(h, M) == 'field':
        return 'carrier'
    return 'type'


def team(h, M):
    r = M.get(h)
    m = (r['module'] if r else 'Mathlib.Core').split('.')
    top, path = (m[1] if len(m) > 1 else 'Core'), ' '.join(m)
    if top == 'AlgebraicGeometry' or re.search(r'Sites|Sheaf|Topos|Grothendieck', path) \
            or (top == 'Algebra' and m[2:3] == ['Category']):
        return TEAM_F
    if top == 'AlgebraicTopology' or re.search(r'Homology|Triangul|Abelian|Shift|Localization|Complex', path) \
            and top in ('CategoryTheory', 'Algebra'):
        return TEAM_E
    if top == 'CategoryTheory':
        return TEAM_D
    for t, tops in TEAMS.items():
        if top in tops:
            return t
    return 'C combinatorics, order, logic, sets'


STAGES = ['skip', 'devices', 'curated', 'round 1', 'round 2', 'round 3', 'tail']
ROUND = {'core': 'round 1', 'proof': 'round 1', 'field': 'round 1', 'closed': 'round 1', 'of types': 'round 1',
         'of objects': 'round 2', 'of three types': 'round 3', 'of unread objects': 'round 3', 'class': 'tail'}


def main():
    M = {r['name']: r for r in G.read_jsonl(os.path.join(G.RAW, 'mathlib.jsonl'))}
    rows = [r for r in read(G.BLOCKED)]
    for r in rows:
        r['heads'] = frozenset(h for h in re.sub(r'via:[^(]+\([^)]*\)', ' ', r['needs']).split()
                               if h not in G.DEVICE_OF and h not in G.READABLE)
        r['u'] = int(r['uses'] or 0)
    objects = [r for r in rows if r['shape'] != 'type']
    n_rows, n_hot, n_cur = collections.Counter(), collections.Counter(), collections.Counter()
    for r in objects:
        for h in r['heads']:
            n_rows[h] += 1
            n_hot[h] += r['u'] >= HOT
    for r in rows:   # a curated row that is a type needs itself
        if r['curated']:
            for h in r['heads'] or {r['name']}:
                n_cur[h] += 1

    stage = {}
    for h in set(n_rows) | set(n_cur):
        k = kind(h, M)
        # the stage `skip` is screened (2026-12-15: its rows are `skip` in the ledger); a head of
        # these kinds that still blocks rows was kept by the screening, and is planned as a type
        if k in ('type', 'programming', 'index category') and n_cur[h]:
            stage[h] = 'curated'
        elif n_rows[h] < MIN_ROWS or not n_hot[h]:
            stage[h] = 'tail'
        elif k in ('map', 'proof data', 'carrier'):
            stage[h] = 'devices'
        else:
            stage[h] = ROUND[mechanism(h, M)]

    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, 'unblock-heads.tsv'), 'w', encoding='utf-8', newline='\n') as f:
        f.write('head\tstage\tteam\tkind\tbuilt\trows\thot\tcurated\tmodule\tsig\n')
        for h in sorted(stage, key=lambda h: (STAGES.index(stage[h]), team(h, M), -n_hot[h], -n_rows[h])):
            r = M.get(h, {})
            f.write('\t'.join([h, stage[h], team(h, M), kind(h, M), mechanism(h, M), str(n_rows[h]), str(n_hot[h]),
                               str(n_cur[h]), r.get('module', ''), G.cut(r.get('shape', {}).get('sig', ''), 160)
                               .replace('\t', ' ').replace('\n', ' ')]) + '\n')

    # a row belongs to the last stage of its heads, and to the team of its rarest head of that stage
    cols = ['name', 'uses', 'shape', 'curated', 'phrase', 'needs', 'sig', 'doc', 'module']
    by = collections.defaultdict(list)
    for r in objects:
        s = max((stage[h] for h in r['heads']), key=STAGES.index)
        hs = [h for h in r['heads'] if stage[h] == s]
        r['stage'], r['team'] = s, team(min(hs, key=lambda h: n_rows[h]), M)
        by[s].append(r)
    for s, rs in by.items():
        rs.sort(key=lambda r: (r['team'], -r['u']))
        with open(os.path.join(OUT, 'unblock-rows-' + s.replace(' ', '') + '.tsv'), 'w', encoding='utf-8',
                  newline='\n') as f:
            f.write('team\t' + '\t'.join(cols) + '\n')
            for r in rs:
                f.write(r['team'] + '\t' + '\t'.join(str(r[c]).replace('\t', ' ') for c in cols) + '\n')

    print(f'{len(rows)} blocked rows: {len(objects)} objects, {len(rows) - len(objects)} types and fields of types')
    print(f'{"stage":10s} {"types":>6s} {"rows":>6s} {"used >= %d" % HOT:>10s} {"curated":>8s}')
    for s in STAGES:
        hs = [h for h in stage if stage[h] == s]
        rs = by.get(s, [])
        print(f'{s:10s} {len(hs):6d} {len(rs):6d} {sum(r["u"] >= HOT for r in rs):10d} '
              f'{sum(bool(r["curated"]) for r in rs):8d}')
    print('\nby team (types / rows / rows used >= %d):' % HOT)
    teams = sorted({team(h, M) for h in stage})
    for s in STAGES[1:6]:
        print(' ', s)
        for t in teams:
            hs = [h for h in stage if stage[h] == s and team(h, M) == t]
            rs = [r for r in by.get(s, []) if r['team'] == t]
            if hs or rs:
                print(f'    {t:50s} {len(hs):4d} {len(rs):6d} {sum(r["u"] >= HOT for r in rs):6d}')
    print('\nlists: mathlib-gap/agents/lists/unblock-heads.tsv, unblock-rows-<stage>.tsv')


if __name__ == '__main__':
    main()
