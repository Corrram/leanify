"""Remember the certificates that were built and compared, by everything they read.

    python scripts/certificate_cache.py select DIR < LIBRARIES > THE ONES TO BUILD
    python scripts/certificate_cache.py record DIR
    python scripts/certificate_cache.py merge DIR OTHER...

A build of every certificate is some gigabytes for each job, more than the caches of a
repository on GitHub may hold together: they pushed each other out, and the small caches of
the audits with them. A line for each certificate that passed is a few bytes.

`select` prints the libraries whose certificate has not passed with the same sources, and
keeps their keys in DIR/pending. `record`, after the build and the comparison of the reports
have passed, moves the pending keys to DIR/passed. `merge` adds what other jobs recorded. The key of a certificate is a hash of the Lean
version, the pinned packages, every source of Leanify, the options and the entry of the
library in lakefile.toml, and every file in the folder of the article, its committed reports
too. A library that imports another article, or whose folder is not the usual one, has no
key and is always built.
"""
import hashlib
from pathlib import Path
import re
import sys

LIMIT = 100000


def digest(paths):
    h = hashlib.sha256()
    for path in sorted(paths, key=lambda p: p.as_posix()):
        data = path.read_bytes()
        h.update(f"{path.as_posix()}\0{len(data)}\0".encode() + data)
    return h.digest()


def sections(lakefile):
    """The part of lakefile.toml for every library, and the entry of each library."""
    common, entries = [], {}
    for part in re.split(r"(?m)^(?=\[\[)", lakefile):
        name = re.search(r'(?m)^name *= *"([^"]+)"', part)
        folder = re.search(r'(?m)^srcDir *= *"([^"]+)"', part)
        if part.startswith("[[lean_lib]]") and name and folder:
            entries[name[1]] = (folder[1], part)
        else:
            common.append(part)
    return "".join(common), entries


def key(name, entries, shared):
    if name not in entries:
        return None
    folder, entry = entries[name]
    root = Path(folder, name)
    if f'globs = ["{name}.+"]' not in entry or not root.is_dir():
        return None
    files = [p for p in root.rglob("*") if p.is_file()]
    for path in files:
        if path.suffix != ".lean":
            continue
        for module in re.findall(r"(?m)^\s*(?:public )?(?:meta )?import (?:all )?([\w.]+)",
                                 path.read_text(encoding="utf-8")):
            if module.split(".")[0] not in {name, "Leanify", "Mathlib", "Lean", "Std", "Batteries"}:
                return None
    h = hashlib.sha256(shared)
    h.update(entry.encode() + b"\0" + digest(files))
    return h.hexdigest()


def keys(names):
    common, entries = sections(Path("lakefile.toml").read_text(encoding="utf-8"))
    sources = [Path("lean-toolchain"), Path("lake-manifest.json"), Path("Leanify.lean"),
               *Path("Leanify").rglob("*.lean")]
    shared = hashlib.sha256(common.encode() + b"\0" + digest(sources)).digest()
    return {name: key(name, entries, shared) for name in names}


def passed(cache):
    record = cache / "passed"
    return record.read_text(encoding="utf-8").splitlines() if record.exists() else []


def select(cache, names):
    cache.mkdir(parents=True, exist_ok=True)
    found = keys(names)
    done = {line.split(" ", 1)[0] for line in passed(cache)}
    todo = [n for n in names if found[n] is None or found[n] not in done]
    (cache / "pending").write_text("".join(f"{found[n]} {n}\n" for n in todo if found[n]),
                                   encoding="utf-8", newline="\n")
    return todo


def write(cache, lines):
    # (each line once, the latest last, and the oldest go first when there are too many)
    kept = list(dict.fromkeys(reversed(lines)))[:LIMIT]
    (cache / "passed").write_text("".join(l + "\n" for l in reversed(kept)),
                                  encoding="utf-8", newline="\n")


def record(cache):
    pending = cache / "pending"
    if not pending.exists():
        return 0
    lines = pending.read_text(encoding="utf-8").splitlines()
    # (the build writes the reports: a certificate counts for the files that are there now)
    now = keys([line.split(" ", 1)[1] for line in lines])
    good = [line for line in lines if now[line.split(" ", 1)[1]] == line.split(" ", 1)[0]]
    write(cache, passed(cache) + good)
    pending.unlink()
    return len(good)


def merge(cache, others):
    cache.mkdir(parents=True, exist_ok=True)
    write(cache, passed(cache) + [line for other in others for line in passed(other)])
    return len(passed(cache))


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    mode, cache = sys.argv[1], Path(sys.argv[2])
    if mode == "select":
        names = sys.stdin.read().split()
        todo = select(cache, names)
        print(f"certificates that passed before with the same sources: {len(names) - len(todo)}, "
              f"to build: {len(todo)}", file=sys.stderr)
        sys.stdout.write("".join(n + "\n" for n in todo))
    elif mode == "record":
        print(f"certificates recorded: {record(cache)}")
    elif mode == "merge":
        print(f"certificates in the record: {merge(cache, map(Path, sys.argv[3:]))}")
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
