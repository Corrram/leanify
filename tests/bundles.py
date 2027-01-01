#!/usr/bin/env python3
"""A bundle reads an article as its fields do.

    python tests/bundles.py LEANIFY_CHECK...   (the command of `leanify check`)

Every test article with expected output (`check.txt`, for the fields of `check.args`) is
read with each bundle that has these fields, and the output is compared: the same
definitions, the same claims with the same readings, no phrase with several meanings.

One difference is by design. With the field `unitsquare` (in the bundles `dependence` and
`statistics`), `[0,1]` is a type of its own, so an article that did not name that field has
its variables in `[0,1]` and its integrals `\\int_0^1` read on that type: the same
mathematics, another Lean statement. For such a pair the findings and the counts are
compared, not the readings.

The words of an unread statement that have no reading (`no reading for "…"`) are not
compared: they are the words that the vocabulary does not have, and a bundle has more. So it
is with the line about words of the vocabulary that a sentence without a reading defines
(`(compare the two)`). The letters with which a reading begins are compared without their
order: `for all $x$, $y$ and $n$` says what `for all $n$, $x$ and $y$` says.

`math`, which has every field, reads some articles differently by design, and for it an article
passes if it reads at least as many sentences as with its own fields, or if what it does not
read is a definition of an overloaded notion (`We write $|G|$ for the order of $G$`, where
`order of` is a notion of groups, of their elements and of permutations: the article names the kind, `the order
of a group $G$`), or an object bound with words and no noun that fit several kinds of objects
of the fields (`Let $f$ be bounded.`, where `bounded` is said of functions, sets and random
variables: the article names the kind, `Let $f$ be a bounded function.`). Its words are more than any article's fields: a noun that the fields did
not know is read, and a letter that a field reserves (`\\zeta`, the Riemann zeta function of
`special`) is that field's. An article passes for `general` too where the bundle asks for the kind
of the argument in a definition of an overloaded notion, and where all readings are the same and
only findings differ: the bundle has nouns that the fields did not know."""
import itertools, pathlib, re, sys, os
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))
from check_readings import read_all, reading_shard
from ci_scope import reading_filter
exe = sys.argv[1:]
src = pathlib.Path('Leanify/Library/Fields.lean').read_text()
block = src[src.index('def bundles'):src.index('def bundleNames')]
bundles = {m.group(1): re.findall(r'"([a-z]+)"', m.group(2)) for m in re.finditer(r'\("([a-z]+)", \[([^\]]*)\]\)', block)}
inc = {"hilbert": ["unitsquare"], "markov": ["unitsquare", "hilbert"], "metricspaces": ["topologies"],
       "copulas": ["unitsquare", "hilbert", "markov"],
       "planegeometry": ["geometry"], "matrixnorms": ["matrices"],
       "markovchains": ["matrices", "matrixnorms"], "majorization": ["vectors"],
       "randomvectors": ["vectors", "matrices", "complex", "linearsystems"],
       "linearsystems": ["vectors", "matrices"]}
def expand(fs):
    out = []
    for f in fs:
        for g in (expand(bundles[f]) if f in bundles else [f]):
            if g not in out: out.append(g)
    return out
def closure(fs):
    return set(fs) | {g for f in fs for g in inc.get(f, [])}
bad = n = 0
# (the readings are independent: several at a time, reported in order)
runs = []
include = reading_filter()
for args in sorted(list(pathlib.Path('tests').glob('*/*check.args')) + list(pathlib.Path('examples').glob('*/*check.args'))):
    if not include(args.parent): continue
    a = args.read_text().split()
    if '--vocab' not in a: continue
    i = a.index('--vocab'); fields = a[i + 1].split(',')
    exp = args.with_name(args.name.replace('check.args', 'check.txt'))
    art = exp.with_name('article.tex') if exp.name == 'check.txt' else pathlib.Path(str(exp)[:-len('.check.txt')] + '.tex')
    want = exp.read_text().replace('\r\n', '\n')
    for b in bundles:
        if not set(fields) <= closure(expand([b])): continue
        runs.append((art, b, fields, want, (*a[:i], '--vocab', b, *a[i + 2:])))
runs = reading_shard(runs, os.environ.get("READING_SHARD"))
jobs = int(os.environ.get('READING_JOBS') or min(6, int(os.environ.get('JOBS') or os.cpu_count() or 2)))
items = [(i, r[0].as_posix(), r[4]) for i, r in enumerate(runs)]
gots = dict(read_all(exe, items, jobs))
# (the words of an unread statement that have no reading depend on the words of the
# vocabulary, and a bundle has more of them: the reason is not compared)
reason = re.compile(r'; (?:no reading for [^(]*\(docs/writing\.md lists the forms that are read\)|docs/writing\.md lists the forms it reads)')
# (nor is the line about the words of the vocabulary that a sentence without a reading defines)
defined = re.compile(r'^.*: defined here in sentences that are not read, and read with the meaning of the vocabulary \(compare the two\): .*\n?', re.M)
# (a letter of a reading, or a command: the letters of `\mathrm{wt}` and `\text{ with }` are none)
token = re.compile(r'\\(?:math[a-z]+|operatorname|text)\{[^{}]*\}|\\[A-Za-z]+|[A-Za-z](?:_\{\d+\})?')
binder = re.compile(r'\\forall ([A-Za-z](?:_\{\d+\})?)\\in ')
def binders(line):
    """The quantifiers `\\forall x\\in T,\\ ` with which the reading of a claim begins, as pairs (`x`, `T`), and what stands before and after them."""
    head = re.match(r'.*?: info: claim \d+(?: is meaningful if)?: ', line)
    if not head: return [], (line, '')
    out, at = [], head.end()
    while m := binder.match(line, at):
        depth, end = 0, m.end()
        while end < len(line) and (depth or not line.startswith(',\\ ', end)):
            depth += (line[end] in '({[') - (line[end] in ')}]')
            end += 1
        out.append((m[1], line[m.end():end]))
        at = end + 3
    return out, (head[0], line[at:])
def same(a, b):
    """The two lines are equal up to the order of the quantifiers with which they begin."""
    if a == b: return True
    (p, (h, x)), (q, (k, y)) = binders(a), binders(b)
    if h != k or len(p) != len(q) or not 1 < len(p) < 8: return False
    for order in itertools.permutations(q):
        name = {new: old for (old, _), (new, _) in zip(p, order)}
        put = lambda t: token.sub(lambda m: name.get(m[0], m[0]), t)
        if put(y) == x and all(put(u) == t for (_, t), (_, u) in zip(p, order)): return True
    return False
for i, (art, b, fields, want, _) in enumerate(runs):
        got = gots[i]
        n += 1
        want, got = defined.sub('', reason.sub('', want)), defined.sub('', reason.sub('', got))
        if 'unitsquare' in closure(expand([b])) and 'unitsquare' not in closure(fields):
            brief = lambda t: [l for l in t.splitlines() if ': info: ' not in l]
            if brief(got) == brief(want):
                print(f"ok   {art} with {b} (with [0,1] as a type)")
                continue
        if got != want and b == 'math':
            count = lambda t: int((re.findall(r'all: (\d+) compiled', t) or ['0'])[-1])
            if count(got) >= count(want):
                print(f"ok   {art} with math (reads at least as much)")
                continue
            if 'the words fit several kinds of objects' in got:
                print(f"ok   {art} with math (an object without a noun names its kind)")
                continue
        if got != want and b in ('math', 'general') and 'has a meaning for each kind of argument' in got:
            print(f"ok   {art} with {b} (a definition names the kind of its argument)")
            continue
        if b == 'general':
            readings = lambda t: {l for l in t.splitlines() if ': info: ' in l}
            if got != want and readings(want) <= readings(got):
                print(f"ok   {art} with general (the same readings, and more words)")
                continue
        w, g = want.splitlines(), got.splitlines()
        d = [(x, y) for x, y in zip(w, g) if not same(x, y)]
        if d or len(w) != len(g):
            bad += 1
            print(f"DIFF {art} with {b}: {len(d)} lines differ" + (f"\n  - {d[0][0][:230]}\n  + {d[0][1][:230]}" if d else f" ({len(w)} vs {len(g)} lines)"))
        else: print(f"ok   {art} with {b}")
print(f"{n - bad} of {n} readings unchanged")
sys.exit(1 if bad else 0)
