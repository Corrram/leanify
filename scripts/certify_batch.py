"""Build the four stages of trusted, independent Gap fixtures in one Lean process.

Use a separate output directory. Lake's normal per-module builds remain independent.
A .ok file lists the namespaces in a successfully compiled module. The evidence
reader reconstructs the source from those fixtures before accepting that list.
"""
import argparse
import shutil
import sys
import tempfile
from pathlib import Path
import re
import subprocess

HEADER = '''import Leanify.Meta
import Leanify.Library.Fields
import Leanify.Readable
import Leanify.Library.TypesModel
import Leanify.Certify
open Lean Elab Command in
elab "#in_file " f:str c:command : command =>
  withReader (fun (ctx : Command.Context) => { ctx with fileName := f.getString }) (elabCommand c)
'''


def source(names):
    parts = [HEADER]
    if not names or len(set(names)) != len(names):
        raise ValueError("expected distinct article names")
    for name in names:
        if not re.fullmatch(r"Gap[A-Za-z0-9_]+", name):
            raise ValueError(f"unexpected Gap fixture name {name}")
        parts.append("\nsection\n")
        imports = {
            "Compiled": ["Leanify.Meta", "Leanify.Library.Fields"],
            "Article": [name + ".Compiled", "Leanify.Readable", "Leanify.Library.TypesModel"],
            "Proofs": [name + ".Article"],
            "Certified": [name + ".Proofs", "Leanify.Certify"],
        }
        for stage, expected in imports.items():
            path = Path("tests", name, stage + ".lean")
            text = path.read_text(encoding="utf-8")
            if re.findall(r"^import (.*)$", text, re.M) != expected:
                raise ValueError(f"unsupported imports in {path}")
            text = re.sub(r"^import .*\n", "", text, flags=re.M)
            text = re.sub(r"^#leanify_", f'#in_file "{path.as_posix()}" #leanify_', text, flags=re.M)
            parts.append(text + "\n")
        parts.append("end\n")
    return "".join(parts)


def index(directory):
    if not directory:
        return {}
    result = {}
    for marker in sorted(directory.glob("Pack*.ok")):
        names = marker.read_text(encoding="utf-8").split()
        src = marker.with_suffix(".lean")
        obj = marker.with_suffix(".olean")
        if src.read_text(encoding="utf-8") != source(names):
            raise ValueError(f"batch source differs from current fixtures: {src}")
        if not src.stat().st_mtime_ns <= obj.stat().st_mtime_ns <= marker.stat().st_mtime_ns:
            raise ValueError(f"stale batch: {marker}")
        for name in names:
            if name in result:
                raise ValueError(f"duplicate batch entry: {name}")
            result[name] = obj
    if not result:
        raise ValueError(f"no completed batches in {directory}")
    return result


def run_batch(command, names, env):
    # Proofs declared in the same Lean process have no imported module.
    # Keep these reports away from the reports written by ordinary Lake builds.
    with tempfile.TemporaryDirectory(dir=".") as temp:
        for name in names:
            article = Path("tests", name, "article.tex")
            copy = Path(temp) / article
            copy.parent.mkdir(parents=True)
            shutil.copyfile(article, copy)
        subprocess.run(command, cwd=temp, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new PackNAME.lean in a scratch directory")
    parser.add_argument("names", nargs="+", help="independent Gap library names")
    args = parser.parse_args()
    path = args.output.absolute()
    if not re.fullmatch(r"Pack[A-Za-z0-9_]+\.lean", path.name):
        parser.error("expected a PackNAME.lean output")
    path.parent.mkdir(parents=True, exist_ok=True)
    obj = path.with_suffix(".olean")
    marker = path.with_suffix(".ok")
    if any(p.exists() for p in (path, obj, marker)):
        parser.error("choose an unused batch name")
    path.write_text(source(args.names), encoding="utf-8", newline="\n")
    if __package__:
        from .check_certificates import lean_env
    else:
        from check_certificates import lean_env
    lib = "leanify_LeanifyNative"
    dll = lib + ".dll" if sys.platform == "win32" else "lib" + lib + (".dylib" if sys.platform == "darwin" else ".so")
    library = Path(".lake/build/lib", dll).absolute()
    command = ["lean", f"--load-dynlib={library}"]
    run_batch([*command, "-DwarningAsError=true", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-R", str(path.parent),
               "-o", str(obj), str(path)], args.names, lean_env())
    marker.write_text("\n".join(args.names) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
