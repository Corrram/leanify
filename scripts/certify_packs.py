"""Certify many ledger articles in few Lean processes, and name the ones that Lake has to build.

    python scripts/certify_packs.py [--size 16] [--jobs 2] < LIBRARIES > THE ONES LEFT FOR LAKE

An article has four modules, and three of them import Mathlib and the meanings of the field
`types`: most of the time of its build is these imports. Here a Lean process imports them
once and elaborates the four files of sixteen articles, one after the other. The commands, the
options and the kernel are the same, and each report has to be the committed one.

Nothing passes here that would not pass alone:

* every file is a section of its own, so its options end with it;
* an article is left for Lake if one of its files has a command whose effect reaches beyond
  the file (an instance, an attribute, a notation, a macro), names another article, or has
  other imports than the standard ones;
* an article is left for Lake if its pack fails or if its report differs. Lake then gives
  the error, or writes the report.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_certificates import lean_env

HEADER = """open Lean Elab Command in
elab "#in_file " f:str c:command : command =>
  withReader (fun (ctx : Command.Context) => { ctx with fileName := f.getString }) (elabCommand c)
"""
BASE = ["Leanify.Meta", "Leanify.Library.Fields", "Leanify.Readable", "Leanify.Certify"]
STAGES = {
    "Compiled": lambda n: [["Leanify.Meta", "Leanify.Library.Fields"], ["Leanify.Meta"]],
    "Article": lambda n: [[n + ".Compiled", "Leanify.Readable"]],
    "Proofs": lambda n: [[n + ".Article"]],
    "Certified": lambda n: [[n + ".Proofs", "Leanify.Certify"]],
}
FAR = re.compile(r"@\[|\b(attribute|instance|notation|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|elab|"
                 r"elab_rules|initialize|declare_\w+|register_\w+|run_cmd|run_elab|run_meta|unsafe|universe|"
                 r"export|deriving|native_decide|sorry|axiom)\b|\bset_option\s+(?!maxRecDepth|maxHeartbeats)")
REPORTS = ["article.leanify." + e for e in ("json", "md", "tex")]


def without_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--.*", " ", text)


def article(name):
    """The Lean meanings of the fields that an article imports and its four files as sections of
    one file, or None if Lake has to build it. (A pack has articles with the same meanings.)"""
    if not re.fullmatch(r"Gap[A-Za-z0-9_]+", name):
        return None
    folder = Path("tests", name)
    if not all((folder / r).is_file() for r in REPORTS):
        return None
    if {p.stem for p in folder.glob("**/*.lean")} != set(STAGES):
        return None
    parts, models = [], ()
    for stage, imports in STAGES.items():
        path = folder / (stage + ".lean")
        text = path.read_text(encoding="utf-8")
        found = re.findall(r"^\s*(?:\w+ )*import (.*)$", text, re.M)
        if stage == "Article":
            models = tuple(m for m in found if re.fullmatch(r"Leanify\.Library\.\w+", m))
            found = [m for m in found if m not in models]
        if found not in imports(name):
            return None
        code = without_comments(text)
        if FAR.search(code) or set(re.findall(r"\bGap[A-Za-z0-9_]+", code)) - {name}:
            return None
        text = re.sub(r"^import .*\n", "", text, flags=re.M)
        text = re.sub(r"^#leanify_", f'#in_file "{path.as_posix()}" #leanify_', text, flags=re.M)
        parts.append(f"\nsection\n{text}\nend\n")
    return models, "".join(parts)


def matches(name, folder):
    """The reports written in `folder` are the committed ones. (A proof of the same process has
    no module, and the report names the module of the proofs.)"""
    for report in REPORTS:
        new = (folder / "tests" / name / report).read_bytes()
        new = new.replace(b'"module": ""', f'"module": "{name}.Proofs"'.encode())
        if new.replace(b"\r\n", b"\n") != Path("tests", name, report).read_bytes().replace(b"\r\n", b"\n"):
            return False
    return True


def certify(models, pack, env, command):
    """The names of the pack whose certificate passed with the committed reports."""
    start = time.time()
    with tempfile.TemporaryDirectory(prefix="leanify-pack-") as temp:
        temp = Path(temp)
        for name, _ in pack:
            (temp / "tests" / name).mkdir(parents=True)
            shutil.copyfile(Path("tests", name, "article.tex"), temp / "tests" / name / "article.tex")
        source = temp / "Pack.lean"
        source.write_text("".join(f"import {m}\n" for m in [*BASE, *models]) + HEADER + "".join(text for _, text in pack), encoding="utf-8", newline="\n")
        run = subprocess.run([*command, str(source)], cwd=temp, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        good = [n for n, _ in pack if run.returncode == 0 and matches(n, temp)]
    print(f"{len(good)} of {len(pack)} certified together in {time.time() - start:.0f} s "
          f"({pack[0][0]} …)", file=sys.stderr, flush=True)
    if run.returncode:
        print("\n".join(l for l in run.stdout.splitlines() if "error" in l)[:2000], file=sys.stderr, flush=True)
    return good


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--size", type=int, default=16)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    names = sys.stdin.read().split()
    groups = {}
    for n in dict.fromkeys(names):
        if (found := article(n)) is not None:
            groups.setdefault(found[0], []).append((n, found[1]))
    packs = [(models, ready[i:i + args.size]) for models, ready in groups.items()
             for i in range(0, len(ready), args.size)]
    if packs:
        subprocess.run(["lake", "build", "LeanifyNative:shared", "+Leanify.Certify", "+Leanify.Readable",
                        "+Leanify.Library.Fields", *sorted({f"+{m}" for models in groups for m in models})], check=True, stdout=sys.stderr)
    lib = "leanify_LeanifyNative"
    dll = lib + ".dll" if sys.platform == "win32" else "lib" + lib + (".dylib" if sys.platform == "darwin" else ".so")
    command = ["lean", f"--load-dynlib={Path('.lake/build/lib', dll).absolute()}", "-DwarningAsError=true",
               "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    # A pack runs in a folder of its own, where elan would choose its default version of Lean.
    env = {**lean_env(), "ELAN_TOOLCHAIN": Path("lean-toolchain").read_text(encoding="utf-8").strip()}
    with ThreadPoolExecutor(args.jobs) as pool:
        done = {n for good in pool.map(lambda p: certify(*p, env, command), packs) for n in good}
    print(f"certified together: {len(done)} of {len(names)}, left for Lake: {len(names) - len(done)}", file=sys.stderr)
    sys.stdout.write("".join(n + "\n" for n in names if n not in done))


if __name__ == "__main__":
    main()
