#!/usr/bin/env python3
"""Integrate an agent's checkpoint into the repository (see mathlib-gap/agents/HANDOFF.md).

  integ.py pre CKPT      apply nonvocab.patch (and core.patch) and run gen.py
  (then build the tools:  lake build leanify glossary)
  integ.py post CKPT     run articles.py, copy proofs/, mark the rows (done/skip/stuck)
  integ.py marks CKPT    only mark the rows
"""
import csv, glob, importlib.util, json, os, re, shutil, subprocess, sys

# (the repository: two levels above this script, or LEANIFY_ROOT)
ROOT = os.environ.get('LEANIFY_ROOT') or os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def sh(cmd, cwd=ROOT, env=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, shell=True, capture_output=True, text=True, env=env)
    out = (r.stdout + r.stderr).strip()
    print(f'$ {cmd}\n' + '\n'.join('  ' + l for l in out.splitlines()[-25:]))
    if check and r.returncode:
        sys.exit(f'FAILED: {cmd}')
    return out


def pre(ck):
    for p in ('core.patch', 'nonvocab.patch'):
        f = os.path.join(ck, p)
        if os.path.exists(f) and os.path.getsize(f) > 0:
            sh(f'patch -p1 --no-backup-if-mismatch --dry-run -s < {f}')
            sh(f'patch -p1 --no-backup-if-mismatch -s < {f}')
    env = dict(os.environ, LEANIFY_ROOT=ROOT)
    sh(f'"{sys.executable}" ' + one(ck, r'gen\d*\.py'), cwd=ck, env=env)
    lf()


def lf():
    """A generator run on Windows may write CRLF; the repository is LF."""
    def git(*a):
        return subprocess.run(['git'] + list(a), cwd=ROOT, capture_output=True, text=True).stdout.split()
    for n in git('diff', '--name-only') + git('ls-files', '--others', '--exclude-standard'):
        f = os.path.join(ROOT, n)
        if os.path.isfile(f):
            b = open(f, 'rb').read()
            if b'\r\n' in b:
                open(f, 'wb').write(b.replace(b'\r\n', b'\n'))


def one(ck, pat):
    fs = [f for f in os.listdir(ck) if re.fullmatch(pat, f)]
    assert len(fs) == 1, (ck, pat, fs)
    return fs[0]


def ledger():
    spec = importlib.util.spec_from_file_location('mi', os.path.join(ROOT, 'scripts/mathlib_item.py'))
    mi = importlib.util.module_from_spec(spec)
    sys.argv = ['x']
    spec.loader.exec_module(mi)
    return mi


def rows_of(ck):
    """(name, status, note) from done/skip/stuck .tsv files (columns name, status) or the batch json."""
    out = []
    f = os.path.join(ck, 'done.txt')
    if os.path.exists(f):
        out += [(l.strip(), 'done', '') for l in open(f, encoding='utf-8') if l.strip() and not l.startswith('#')]
    for kind, fn in (('done', 'done'), ('skip', 'skip'), ('stuck', 'stuck'), ('stuck', 'blocked')):
        f = os.path.join(ck, fn + '.tsv')
        if not os.path.exists(f):
            continue
        lines = [l for l in open(f, encoding='utf-8') if not l.startswith('#')]
        if lines and not lines[0].startswith('name\t'):
            ncol = len(lines[0].rstrip('\n').split('\t'))
            lines = [('name\tstatus\n' if ncol == 2 else 'name\tuses\tstatus\n')] + lines
        for r in csv.DictReader(lines, delimiter='\t'):
            nm = (r.get('name') or '').strip().strip('`')
            if not nm:
                continue
            st = (r.get('status') or r.get('note') or r.get('reason') or '').strip()
            if st.lower().startswith('not done in this batch'):
                continue  # (left open: the agent comes back to it)
            note = re.sub(r'^(skip|stuck|blocked|drafted|done)\s*:?\s*', '', st, flags=re.I)
            if kind == 'done':
                note = ''
            elif kind == 'stuck' and not note:
                note = st
            out.append((nm, kind, note))
    if not out:
        for jf in glob.glob(os.path.join(ck, 'b*.json')):
            d = json.load(open(jf))
            if not isinstance(d, dict):
                continue
            for nm in d.get('done', []):
                out.append((nm if isinstance(nm, str) else nm[0], 'done', ''))
            for kind in ('skip', 'stuck'):
                v = d.get(kind, {})
                items = v.items() if isinstance(v, dict) else [(x[0], x[1]) if isinstance(x, list) else (x, '') for x in v]
                for nm, why in items:
                    out.append((nm, kind, why))
    return out


def marks(ck):
    mi = ledger()
    header, rows = mi.read_ledger()
    by = {}
    for r in rows:
        by.setdefault(r['name'], []).append(r)
    n = {'done': 0, 'skip': 0, 'stuck': 0}
    missing = []
    for nm, kind, note in rows_of(ck):
        if nm not in by:
            missing.append(nm)
            continue
        for r in by[nm]:
            r['status'] = kind
            r['note'] = note.replace('\t', ' ')[:300]
        n[kind] += 1
    mi.write_ledger(header, rows)
    print('marked', n, 'not in the ledger:', len(missing), missing[:8])


def post(ck):
    env = dict(os.environ, LEANIFY_ROOT=ROOT)
    sh(f'"{sys.executable}" ' + one(ck, r'articles\d*\.py'), cwd=ck, env=env)
    lf()
    for p in glob.glob(os.path.join(ck, 'proofs', '*.Proofs.lean')):
        name = os.path.basename(p)[:-len('.Proofs.lean')]
        d = os.path.join(ROOT, 'tests', name)
        if os.path.isdir(d):
            shutil.copy(p, os.path.join(d, 'Proofs.lean'))
        else:
            print('no test directory for', name)
    marks(ck)


if __name__ == '__main__':
    if len(sys.argv) != 3 or sys.argv[1] not in ('pre', 'post', 'marks'):
        sys.exit(__doc__)
    cmd, ck = sys.argv[1], os.path.abspath(sys.argv[2])
    {'pre': pre, 'post': post, 'marks': marks}[cmd](ck)
