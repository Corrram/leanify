"""Recheck the final certificates of small, independent ledger articles together.

Lake builds each Compiled, Article and Proofs module separately. Only the standard
final command is batched. Compare every generated report with the saved one and
leave the original files unchanged. Full builds still build each Certified module.
"""
import argparse
import json
import os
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
open Lean Elab Command in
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


def build_proofs(dirs):
    # #leanify_semantics writes preliminary reports into the source directory.
    # Preserve the exact comparison inputs even if a later proof fails.
    saved = {p: p.read_bytes() for d in dirs for ext in ("json", "md", "tex")
             for p in [d / f"article.leanify.{ext}"]}
    try:
        subprocess.run(["lake", "build", "LeanifyNative:shared", "+Leanify.Certify",
                        *[f"+{d.name}.Proofs" for d in dirs]], check=True)
    finally:
        for path, data in saved.items():
            if not path.exists() or path.read_bytes() != data:
                path.write_bytes(data)


def native_libraries():
    # The compiler as native code (scripts/lake_libs.py): Lean loads a library after those
    # that it uses.
    pre, ext = ("", ".dll") if sys.platform == "win32" else ("lib", ".dylib" if sys.platform == "darwin" else ".so")
    return [f"--load-dynlib={Path('.lake/build/lib', pre + 'leanify_' + lib + ext).absolute()}"
            for lib in ("LeanifyBase", "LeanifyVocabulary", "LeanifyNative")]


def lean_env():
    # Resolve only dependencies pinned by this project. A direct Lean invocation
    # on Windows can otherwise inherit just the toolchain search path.
    manifest = json.loads(Path("lake-manifest.json").read_bytes())
    roots = [Path(".")]
    for package in manifest["packages"]:
        roots.append(Path(manifest["packagesDir"]) / package["name"] / (package.get("subDir") or ""))
    paths = [str((root / ".lake/build/lib/lean").resolve()) for root in roots]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(paths))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("articles", type=Path, nargs="+")
    args = parser.parse_args()
    dirs = list(dict.fromkeys(args.articles))
    for d in dirs:
        fixture(d)
    for start in range(0, len(dirs), 128):
        build_proofs(dirs[start:start + 128])
    for start in range(0, len(dirs), 8):
        chunk = dirs[start:start + 8]
        with tempfile.TemporaryDirectory(dir=".lake") as temp:
            out = Path(temp).relative_to(Path.cwd()) if Path(temp).is_absolute() else Path(temp)
            source = generate(chunk, out)
            subprocess.run(["lean", *native_libraries(),
                            "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                            str(source)], env=lean_env(), check=True)
            compare(chunk, out)
            print(f"{start + len(chunk)} of {len(dirs)} certificates matched", flush=True)


if __name__ == "__main__":
    main()
