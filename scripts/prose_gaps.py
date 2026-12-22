#!/usr/bin/env python3
"""Which sentences of real articles are prose, and why: the measurements of docs/prose-plan.md.

    python scripts/prose_gaps.py collect DIR [--vocab FIELDS]   # DIR as `arxiv_survey.py fetch` writes it
    python scripts/prose_gaps.py stats DIR                      # outcomes by environment, gap counts
    python scripts/prose_gaps.py diff DIR_BEFORE DIR_AFTER      # sentences whose outcome changed
    python scripts/prose_gaps.py probe scripts/prose_cases.txt [--vocab FIELDS]

`collect` runs `leanify check MAIN --prose --claims --json` on every article of DIR and writes
`DIR/ID.sentences.json`, one record per sentence (environment, outcome, text, and for prose the
reason the checker gives: where the reading stops). `stats` tallies the outcomes of the
sentences of results (theorem, lemma, proposition, corollary, definition, conjecture), counts
the constructions of the plan among those that are not read, and the words at which the
reading of their prose sentences stops. `diff`
compares two collections of the same articles (before and after a change of the checker).
`probe` checks one theorem per line of a file and says which are read.

The sources in DIR are the authors'; they are read here, not redistributed.
"""
import argparse, collections, glob, json, os, re, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = os.path.join(ROOT, '.lake', 'build', 'bin', 'leanify' + ('.exe' if os.name == 'nt' else ''))
RESULTS = {'theorem', 'lemma', 'proposition', 'corollary', 'definition', 'conjecture'}

# The constructions of docs/prose-plan.md, as patterns over the source of a sentence. A
# sentence may have several; a count is an upper bound of what one construction unblocks.
GAPS = {
    'W4 definition inside a statement (:=, denote, we call, is called, put, set, write)':
        r':=|\\coloneqq|\bdenotes?\b|\bwe call\b|\bis called\b|\bput \$|\bset \$|\bwe write\b',
    'W5 citation or reference inside a statement': r'\\cite|\\ref\{|\\eqref|\bby (Theorem|Lemma|Proposition|Corollary)',
    'W1 not text (\\fi, tikz and diagram macros, item headings)':
        r'^\\fi\b|\\(draw|node|blab|tlab|mbars|ubox|sstr)\b|^\\label\{[^}]*\}\s*\\emph|tikzpicture',
    'W2 trailing where-clause': r'\bwhere\b',
    'W2 asymptotics (as $n\\to\\infty$, O, o, \\sim)': r'\bas\s*(\$|\\\(|\})|\\text(normal)?\{\s*as\b|\bO\(|\bo\(|\\sim\b|\\asymp',
    'W2 dependence of constants (depending on, independent of, uniformly in)':
        r'depending (only )?on|independent of|uniformly in|uniform in',
    'W3 family notation with an index range ((a_n)_{n\\ge1}, \\{q_k\\}_{k\\in})': r'\)_\{|\\\}_\{',
    'W3 lists of statements (the following are equivalent / hold, (i), \\item)':
        r'following (are equivalent|conditions|statements|properties|hold)|\\item|\(i\)|\(ii\)',
    'W2 a consequence in the same sentence (; in particular, so that, hence)':
        r'[;,]\s*(in particular|so that|hence|thus|and hence|consequently)\b',
    'W2 a quantifier inside such that': r'such that.*\bfor (all|every|any|each)\b',
    'W3 Suppose that $x$ is a NOUN (a hypothesis that binds)': r'^(Suppose|Assume)( that)? \$[^$]*\$ (is|are) (a|an)\b',
    'W3 either ... or in a relative clause': r'\beither\b',
}


def main_file(d):
    m = os.path.join(d, 'MAIN')
    if os.path.exists(m):
        return os.path.join(d, open(m, encoding='utf-8').read().strip())
    for f in sorted(glob.glob(os.path.join(d, '*.tex'))):
        if 'begin{document}' in open(f, encoding='utf-8', errors='replace').read():
            return f
    return None


def collect(args):
    for d in sorted(glob.glob(os.path.join(args.dir, '*', ''))):
        main = main_file(d)
        if not main:
            continue
        key = os.path.basename(os.path.dirname(d))
        extra = ['--vocab', args.vocab] if args.vocab else []
        r = subprocess.run([EXE, 'check', main, '--prose', '--claims', '--json'] + extra,
                           capture_output=True, text=True, encoding='utf-8', errors='replace')
        try:
            data = json.loads(r.stdout)
        except ValueError:
            print(key, 'no JSON from the checker', file=sys.stderr)
            continue
        rows = [dict(env=s['environment'], outcome=s['outcome'], line=s['line'], text=s['text'],
                     message=s.get('message', ''), reason=s.get('reason', '')) for s in data['sentences']]
        json.dump(rows, open(os.path.join(args.dir, key + '.sentences.json'), 'w', encoding='utf-8'),
                  ensure_ascii=False)
        print(key, len(rows), 'sentences')


def load(d):
    out = {}
    for f in sorted(glob.glob(os.path.join(d, '*.sentences.json'))):
        out[os.path.basename(f)[:-len('.sentences.json')]] = json.load(open(f, encoding='utf-8'))
    return out


def stats(args):
    data = load(args.dir)
    out = collections.Counter()
    for rows in data.values():
        for r in rows:
            out[(r['env'] in RESULTS, r['outcome'])] += 1
    for res in (True, False):
        t = sum(v for (k, _), v in out.items() if k == res)
        print('results' if res else 'other  ', t, 'sentences:',
              ', '.join(f"{o} {out[(res, o)]}" for o in ('compiled', 'failed', 'prose')))
    S = [(k, r) for k, rows in data.items() for r in rows if r['env'] in RESULTS and r['outcome'] != 'compiled']
    tot, papers = collections.Counter(), collections.defaultdict(set)
    for k, r in S:
        for g, rx in GAPS.items():
            if re.search(rx, r['text'], re.I | re.S):
                tot[g] += 1; papers[g].add(k)
    print(f'\nsentences of results not read: {len(S)}')
    for g, n in tot.most_common():
        print(f'{n:5}  {g}  ({len(papers[g])} articles)')
    # where the reading of the prose sentences of results stops (the `reason` of the checker):
    # the first word that no form reads after a beginning that is read, or the first word of
    # a sentence whose beginning no form reads
    stops = collections.Counter()
    for k, r in S:
        m = re.search(r'none reads it with "([^"\s]+)', r.get('reason', '')) or \
            re.search(r'no form reads its beginning "([^"\s]+)', r.get('reason', ''))
        if m and r['outcome'] == 'prose':
            stops[('after a read beginning: ' if 'none reads' in m.group(0) else 'at the start: ') + m.group(1)] += 1
    if stops:
        print('\nprose sentences of results, by the word where the reading stops:')
        for w, n in stops.most_common(25):
            print(f'{n:5}  {w}')


def diff(args):
    a, b = load(args.before), load(args.after)
    moves = collections.Counter()
    for k in sorted(set(a) & set(b)):
        if len(a[k]) != len(b[k]):
            print(k, 'the sentences differ in number; compared by text')
        bt = {r['text']: r['outcome'] for r in b[k]}
        for r in a[k]:
            o = bt.get(r['text'])
            if o and o != r['outcome']:
                moves[(r['outcome'], o)] += 1
                if args.show:
                    print(f"{k}:{r['line']} {r['outcome']} -> {o}: {r['text'][:120]!r}")
    for (x, y), n in sorted(moves.items()):
        print(f'{n:5}  {x} -> {y}')


def probe(args):
    cases = [c for c in open(args.file, encoding='utf-8').read().splitlines() if c.strip() and not c.startswith('#')]
    body = ''.join('\\begin{theorem}\n' + c + '\n\\end{theorem}\n' for c in cases)
    extra = ['--vocab', args.vocab] if args.vocab else []
    with tempfile.TemporaryDirectory(prefix='leanify-probe-') as tmp:
        f = os.path.join(tmp, 'probe.tex')
        with open(f, 'w', encoding='utf-8', newline='\n') as out:
            out.write('\\documentclass{article}\n\\begin{document}\n' + body + '\\end{document}\n')
        run = subprocess.run([EXE, 'check', f, '--claims', '--prose', '--json', *extra],
                             stdout=subprocess.PIPE, encoding='utf-8')
        if run.returncode not in (0, 1):  # Findings give status 1.
            run.check_returncode()
        report = json.loads(run.stdout)
    # A claim after an unread hypothesis does not make the entire case readable.
    claims = {c['sentence'] for c in report['claims'] if not c['after']}
    ok = 0
    for i, c in enumerate(cases):
        line = 4 + 3 * i
        sentences = [s for s in report['sentences'] if s['line'] == line]
        r = [f":{line}:{w['column']}: warning: {w['message']}" for w in report['findings']
             if w['line'] == line and w['severity'] == 'warning']
        good = (not r and any(s['index'] in claims for s in sentences)
                and all(s['outcome'] == 'compiled' for s in sentences))
        ok += good
        print(('READ  ' if good else 'NO    ') + c[:120])
        if not good:
            for x in r:
                print('        ' + x[:260])
    print(f'{ok} of {len(cases)} read')


def cli():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('collect'); c.add_argument('dir'); c.add_argument('--vocab')
    s = sub.add_parser('stats'); s.add_argument('dir')
    d = sub.add_parser('diff'); d.add_argument('before'); d.add_argument('after'); d.add_argument('--show', action='store_true')
    q = sub.add_parser('probe'); q.add_argument('file'); q.add_argument('--vocab')
    a = p.parse_args()
    {'collect': collect, 'stats': stats, 'diff': diff, 'probe': probe}[a.cmd](a)


if __name__ == '__main__':
    cli()
