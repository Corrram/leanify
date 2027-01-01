#!/usr/bin/env python3
"""The libraries of the checker in `lakefile.toml`.

The modules of `Leanify/` that import no Mathlib are three libraries: `LeanifyBase` (what the
vocabulary is written in), `LeanifyVocabulary` (the vocabulary) and `LeanifyNative` (the
compiler and the reports). Lake compiles them to native code (`precompileModules`) and Lean
loads that code when it builds an article, so the compiler runs as it does in the checker
and is not interpreted. `Leanify` has the modules that import Mathlib (the meanings, the
tactics, the commands that need them); compiling those would mean compiling Mathlib.

A project that uses Leanify loads each library as one file, and a file of this kind has at
most 65,535 symbols on Windows: the three together have about 85,000 (0.15.4 had 57,225).
With these three, a change of the compiler builds no vocabulary again, and a change of the
vocabulary builds of the compiler only what uses it (`Check.lean` and the reports).

Lake tells the modules of a library by their names only, so all libraries list theirs.
A new module, or a new import of Mathlib, changes the lists:

    python scripts/lake_libs.py           # check that lakefile.toml has the lists (CI)
    python scripts/lake_libs.py --write   # write them
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LAKEFILE = os.path.join(ROOT, "lakefile.toml")
BEGIN = "# >>> the libraries of the checker: `python scripts/lake_libs.py --write` writes this part"
END = "# <<< the libraries of the checker"
# what Lean has compiled already: a module that imports only these and such modules is native
NATIVE = ("Lean", "Std", "Init")
# the libraries of native code, each after those that it uses (scripts/check_certificates.py
# loads them in this order)
VOCABULARY = "Leanify.Library."


def modules():
    """Each module of the checker with its imports."""
    imp = {}
    for root, _, files in os.walk(os.path.join(ROOT, "Leanify")):
        for f in files:
            if f.endswith(".lean"):
                path = os.path.join(root, f)
                name = os.path.relpath(path, ROOT)[:-5].replace(os.sep, ".")
                imp[name] = path
    imp["Leanify"] = os.path.join(ROOT, "Leanify.lean")
    out = {}
    for name, path in imp.items():
        with open(path, encoding="utf-8") as h:
            out[name] = re.findall(r"^(?:public\s+)?import\s+(?:all\s+)?(\S+)", h.read(), re.M)
    return out


def split(imp):
    """The modules that import no Mathlib, and the others."""
    memo = {}

    def outside(m):
        if m not in memo:
            memo[m] = False  # (imports have no cycles)
            memo[m] = any(outside(i) if i in imp else i.split(".")[0] not in NATIVE for i in imp[m])
        return memo[m]

    return sorted(m for m in imp if not outside(m)), sorted(m for m in imp if outside(m))


def layers(imp, native):
    """The native modules: those that the vocabulary uses, the vocabulary, the others."""
    memo = {}

    def uses(m):
        if m not in memo:
            memo[m] = {m}.union(*(uses(i) for i in imp[m] if i in imp))
        return memo[m]

    vocabulary = [m for m in native if m.startswith(VOCABULARY)]
    base = {i for m in vocabulary for i in uses(m)} - set(vocabulary)
    return sorted(base), vocabulary, [m for m in native if m not in base and m not in vocabulary]


def names(key, ms):
    return key + " = [\n" + "".join('  "%s",\n' % m for m in ms) + "]\n"


def block():
    imp = modules()
    native, rest = split(imp)
    base, vocabulary, compiler = layers(imp, native)
    return (BEGIN + "\n"
            "[[lean_lib]]\n"
            "# The compiler, the vocabulary and the reports import no Mathlib. Lake compiles them to\n"
            "# native code, which Lean loads when it builds an article: the compiler then runs as it\n"
            "# does in the checker, and is not interpreted. They are three libraries, because Windows\n"
            "# has a limit for one (`scripts/lake_libs.py`). This one has what the vocabulary uses.\n"
            'name = "LeanifyBase"\n'
            "precompileModules = true\n"
            + names("globs", base) + names("roots", base) + "\n"
            "[[lean_lib]]\n"
            "# The vocabulary.\n"
            'name = "LeanifyVocabulary"\n'
            "precompileModules = true\n"
            + names("globs", vocabulary) + names("roots", vocabulary) + "\n"
            "[[lean_lib]]\n"
            "# The compiler and the reports. `lake build LeanifyNative:shared` builds all three.\n"
            'name = "LeanifyNative"\n'
            "precompileModules = true\n"
            + names("globs", compiler) + names("roots", compiler) + "\n"
            "[[lean_lib]]\n"
            "# The Mathlib meanings, the tactics and the commands that need them. (No root `Leanify`:\n"
            "# a root owns every module that its name begins.)\n"
            'name = "Leanify"\n'
            + names("globs", rest) + names("roots", [m for m in rest if m != "Leanify"])
            + END + "\n")


def main():
    with open(LAKEFILE, encoding="utf-8", newline="") as h:
        text = h.read()
    nl = "\r\n" if "\r\n" in text else "\n"
    new = block().replace("\n", nl)
    m = re.search(re.escape(BEGIN) + r".*?" + re.escape(END) + r"\r?\n", text, re.S)
    if m is None:
        sys.exit("lakefile.toml: no part between `%s` and `%s`" % (BEGIN, END))
    if m.group(0) == new:
        return
    if "--write" not in sys.argv[1:]:
        sys.exit("lakefile.toml: the libraries of the checker do not list the modules of Leanify/ "
                 "as they are: run `python scripts/lake_libs.py --write`")
    with open(LAKEFILE, "w", encoding="utf-8", newline="") as h:
        h.write(text[:m.start()] + new + text[m.end():])
    print("wrote lakefile.toml")


if __name__ == "__main__":
    main()
