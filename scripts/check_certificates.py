"""Recheck the final certificates of small, independent ledger articles together.

Lake builds each Compiled, Article and Proofs module separately. Only the standard
final command is batched. Compare every generated report with the saved one and
leave the original files unchanged. Full builds still build each Certified module.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def fixture(directory):
    name = directory.name
    if not re.fullmatch(r"Gap[A-Za-z0-9_]+", name) or directory != Path("tests") / name:
        raise ValueError(f"{directory}: expected tests/Gap…")
    command = f'#leanify_certify {name} "article.tex" using {name}.Proofs'
    # Accept only the standard generated file. Extra commands must never be skipped.
    expected = f"""import {name}.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `{name}.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

{command}"""
    if (directory / "Certified.lean").read_text(encoding="utf-8").strip() != expected:
        raise ValueError(f"{directory}: custom certificate, use lake build {name}")
    report = json.loads((directory / "article.leanify.json").read_bytes())
    if not 1 <= len(report["claims"]) <= 8 or any(
        c["role"] != "statement" or c["premises"] or c["status"] != "companion"
        or c["module"] != name + ".Proofs" for c in report["claims"]
    ):
        raise ValueError(f"{directory}: use lake build {name} for this proof structure")
    return command


def generate(dirs, out):
    imports = [f"import {d.name}.Proofs" for d in dirs]
    commands = []
    for d in dirs:
        command = fixture(d)
        target = out / d.name
        target.mkdir()
        shutil.copyfile(d / "article.tex", target / "article.tex")
        # resolvePath uses the command's file name. Preserve the relative article
        # name in the report while writing to a fresh directory per article.
        commands.append(f'#in_file "{target.as_posix()}/Certified.lean" {command}')
    source = "\n".join(imports) + """
import Leanify.Certify
open Lean Elab Command
elab "#in_file " f:str c:command : command =>
  withReader (fun (ctx : Command.Context) => { ctx with fileName := f.getString }) (elabCommand c)
""" + "\n".join(commands) + "\n"
    path = out / "Batch.lean"
    path.write_text(source, encoding="utf-8")
    return path


def compare(dirs, out):
    for d in dirs:
        for ext in ("json", "md", "tex"):
            report = f"article.leanify.{ext}"
            if (out / d.name / report).read_bytes() != (d / report).read_bytes():
                raise ValueError(f"{d / report} differs, check with lake build {d.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("articles", type=Path, nargs="+")
    args = parser.parse_args()
    dirs = list(dict.fromkeys(args.articles))
    for d in dirs:
        fixture(d)
    lib = "leanify_LeanifyNative"
    dll = lib + ".dll" if sys.platform == "win32" else "lib" + lib + (".dylib" if sys.platform == "darwin" else ".so")
    for start in range(0, len(dirs), 128):
        subprocess.run(["lake", "build", "LeanifyNative:shared", "+Leanify.Certify",
                        *[f"+{d.name}.Proofs" for d in dirs[start:start + 128]]], check=True)
    for start in range(0, len(dirs), 8):
        chunk = dirs[start:start + 8]
        with tempfile.TemporaryDirectory(dir=".lake") as temp:
            out = Path(temp).relative_to(Path.cwd()) if Path(temp).is_absolute() else Path(temp)
            source = generate(chunk, out)
            subprocess.run(["lake", "env", "lean", f"--load-dynlib=.lake/build/lib/{dll}",
                            "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                            str(source)], check=True)
            compare(chunk, out)
            print(f"{start + len(chunk)} of {len(dirs)} certificates matched", flush=True)


if __name__ == "__main__":
    main()
