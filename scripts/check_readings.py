"""Run saved readings, reusing an explicit vocabulary within each checker process."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
from itertools import islice
import json
import os
from pathlib import Path
import re
import subprocess
import sys

# What no reading has: the author compares it with the text.
NEVER = [("the place of an argument (#)", re.compile(r"(?<!\\)#")),
         ("a key of the compiler (@)", re.compile("@")),
         ("the elements of a type without its name", re.compile(r"\\mapsto \\top(?!\\land)"))]


def cases(paths):
    if not paths:
        if __package__:
            from .ci_scope import reading_filter
        else:
            from ci_scope import reading_filter
        include = reading_filter()
        paths = sorted(p for root in ("examples", "tests")
                       for p in Path(root).glob("*/*check.txt") if include(p.parent))
    for path in paths:
        if path.is_dir():
            path = path / "check.txt"
        if path.suffix == ".tex":
            path = path.with_suffix(".check.txt") if path.name != "article.tex" else path.with_name("check.txt")
        if not path.is_file() or not path.name.endswith("check.txt"):
            raise ValueError(f"No saved reading at {path}")
        base = path.name[:-len("check.txt")]
        tex = path.with_name(base + "tex" if base else "article.tex")
        opts = path.with_name(base + "check.args")
        args = tuple(opts.read_text(encoding="utf-8").split()) if opts.exists() else ()
        yield path, tex.as_posix(), args


def reading_shard(items, spec):
    """Stripe an ordered set of comparisons before grouping by vocabulary."""
    if not spec:
        return items
    part, total = map(int, spec.split("/"))
    if not 1 <= part <= total:
        raise ValueError(f"Expected READING_SHARD=K/N with 1 <= K <= N, got {spec}")
    return items[part - 1::total]


def batches(items, jobs):
    groups = defaultdict(list)
    for expected, tex, args in items:
        # Without --vocab, the article or its Compiled.lean determines the fields.
        if "--vocab" not in args:
            yield args, [(expected, tex)]
        else:
            groups[args].append((expected, tex))
    for args, group in sorted(groups.items(), key=lambda pair: -len(pair[1])):
        for i in range(min(jobs, len(group))):
            stripe = group[i::jobs]
            for start in range(0, len(stripe), 64):
                yield args, stripe[start:start + 64]


def run(checker, batch):
    args, group = batch
    if len(group) == 1:
        expected, tex = group[0]
        p = subprocess.run([*checker, "check", tex, *args], stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.returncode not in (0, 1):
            raise RuntimeError(f"{tex}: checker exited {p.returncode}: {p.stdout[:400]!r}")
        return [(expected, p.stdout.decode("utf-8").replace("\r\n", "\n"))]
    paths = "".join(tex + "\n" for _, tex in group)
    p = subprocess.run([*checker, "check-batch", *args], input=paths.encode("utf-8"),
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode or p.stderr:
        raise RuntimeError(f"Batch starting at {group[0][1]} exited {p.returncode}: "
                           + p.stderr.decode("utf-8", errors="replace"))
    records = p.stdout.splitlines()
    if len(records) != len(group):
        raise RuntimeError(f"Expected {len(group)} readings, received {len(records)}")
    result = []
    for (expected, tex), data in zip(group, records):
        record = json.loads(data)
        if record["file"] != tex or record["status"] not in (0, 1):
            raise RuntimeError(f"Unexpected checker result for {tex}: {record}")
        result.append((expected, record["output"].replace("\r\n", "\n")))
    return result


def never(output):
    """The readings (`article.tex:9:1: info: …`) with a sign that belongs in none."""
    for line in output.splitlines():
        if ": info: " in line:
            for what, sign in NEVER:
                if sign.search(line):
                    yield what, line


def read_all(checker, items, jobs):
    results = []
    with ThreadPoolExecutor(jobs) as pool:
        for batch in pool.map(lambda spec: run(checker, spec), batches(items, jobs)):
            results.extend(batch)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", type=Path, help="article directory, .tex or check.txt")
    parser.add_argument("--checker", default=".lake/build/bin/leanify" + (".exe" if os.name == "nt" else ""))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--update", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    checker = str(Path(args.checker).resolve())
    items = list(cases(args.paths))
    if not items:
        parser.error("No saved readings found")
    if not args.paths and not args.update:
        items = reading_shard(items, os.environ.get("READING_SHARD"))
    results = read_all([checker], items, args.jobs)
    failures = 0
    for path, output in sorted(results):
        for what, line in never(output):
            failures += 1
            print(f"SIGN {path}: a reading has {what}: {line}")
        old = path.read_text(encoding="utf-8")
        if old == output:
            continue
        if args.update:
            path.write_bytes(output.encode("utf-8"))
            print("wrote", path)
            continue
        failures += 1
        print("DIFF", path)
        diff = unified_diff(old.splitlines(), output.splitlines(), fromfile=str(path),
                            tofile="checker", lineterm="")
        print("\n".join(islice(diff, 20)))
    print(f"{len(results)} readings checked, {failures} mismatches")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
