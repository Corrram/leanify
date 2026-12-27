"""Show the first blocker and recheck one proposed edit in a temporary copy."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import tempfile

from leanify_suggest import Files, check, checker, compiled_texts


def classify(message):
    if re.search(r"ambiguous|different meanings|several meanings", message):
        return "author choice"
    if re.search(r"is not defined|is then undefined|is not introduced|say what kind", message):
        return "missing declaration"
    if re.search(r"unknown noun|unknown notation|unknown adjective", message):
        return "unsupported vocabulary"
    return "unread construction"


def groups(report):
    """Use only the checker's explicit links. Homonyms in other scopes stay separate."""
    sentences = report["sentences"]
    result = []
    for warning in report["findings"]:
        if warning["severity"] != "warning":
            continue
        file, line, col = (warning[k] for k in ("file", "line", "column"))
        msg = warning["message"]
        src = next((s for s in sentences if (s["file"], s["line"], s["column"])
                    == (file, line, col)), None)
        linked = {line}
        for match in re.finditer(r"(?:the same at|is then undefined at) lines? (\d+(?:, \d+)*)", msg):
            linked.update(map(int, match[1].split(", ")))
        affected = {}
        for s in sentences:
            if s["file"] != file or s["line"] not in linked or not s["env"]:
                continue
            if s["line"] == line and src and src["env"] != s["env"]:
                continue
            affected[s["env"]] = s["label"] or f'{s["environment"]} at line {s["line"]}'
        if src:
            for c in report["claims"]:
                if src["index"] in c["after"]:
                    dep = sentences[c["sentence"]]
                    affected[dep["env"]] = dep["label"] or f'{dep["environment"]} at line {dep["line"]}'
        result.append(dict(file=file, line=line, column=col,
                           endLine=src["endLine"] if src else line,
                           endColumn=src["endColumn"] if src else col,
                           category=classify(msg), message=msg,
                           affected=list(affected.values()), lines=sorted(linked),
                           sentence=src["index"] if src else None))
    return result


def readings(report):
    sentences, claims = report["sentences"], report["claims"]

    def key(c):
        return (sentences[c["sentence"]]["text"], c["role"], c["reading"], tuple(c["cites"]))

    return Counter((key(c), tuple(key(claims[i]) for i in c["premises"]),
                    tuple(sentences[i]["text"] for i in c.get("hypothesisSources", [])))
                   for c in claims if not c["after"])


def trial(cmd, cwd, path, vocab, report, old, new):
    """One exact replacement. Never edit the user's files or run TeX."""
    # A lower warning count alone would reward deletion of an unread condition.
    # Restrict trials to rephrasing with the same ordered inline formulas.
    def protected(t):
        tokens = re.findall(r"\$[^$]*\$|\\\(.+?\\\)|\\\[.+?\\\]|\\begin\{.*?\}.*?\\end\{.*?\}|"
                          r"\b(?:if|unless|except|only|whenever|provided|otherwise|when|not|every|all|some)\b",
                          t, re.S | re.I)
        return [t.lower() if t.isalpha() else t for t in tokens]
    if protected(old) != protected(new):
        return "rejected, changed formulas or logical qualifiers"
    if not any(s["text"] == old and s["outcome"] != "compiled" for s in report["sentences"]):
        return "not tried, select a complete unread sentence"
    with tempfile.TemporaryDirectory() as work:
        files = Files(path, report, Path(work))
        if not old or sum(t.count(old) for t in files.text.values()) != 1:
            return "not tried, the original text must occur exactly once"
        name = next(n for n, t in files.text.items() if old in t)
        text = files.text[name]
        start = text.index(old)
        files.text[name] = text[:start] + new + text[start + len(old):]
        files.flush()
        after = check(cmd, cwd, files.article, vocab)
        if Counter(compiled_texts(report)) - Counter(compiled_texts(after)) or readings(report) - readings(after):
            return "rejected, a previous reading was lost or changed"
        if not new.strip() or len(groups(after)) >= len(groups(report)):
            return "no verified improvement in warning count"
        inside = [s for s in after["sentences"] if files.key(s["file"]) == name
                  and start <= files.offset(name, s["line"], s["column"]) < start + len(new)]
        if not inside or any(s["outcome"] != "compiled" for s in inside):
            return "rejected, the replacement did not compile completely"
        if any(after["claims"][k]["after"] for s in inside for k in s["claims"]):
            return "rejected, the replacement depends on unread context"
        return f"rechecked, {len(groups(report))} → {len(groups(after))} warnings. Review the intended meaning"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("article", type=Path)
    parser.add_argument("--leanify")
    parser.add_argument("--vocab")
    parser.add_argument("--try", nargs=2, dest="edit", metavar=("OLD", "NEW"))
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    path = args.article.resolve()
    cmd, cwd = checker(path, args.leanify)
    report = check(cmd, cwd, path, args.vocab)
    blocks = groups(report)
    repair = None
    if args.edit:
        repair = trial(cmd, cwd, path, args.vocab, report, *args.edit)
    if args.json:
        print(json.dumps(dict(blockers=blocks, repair=repair), ensure_ascii=False))
        return
    if blocks:
        b = blocks[0]
        print(f'{b["file"]}:{b["line"]}:{b["column"]}–{b["endLine"]}:{b["endColumn"]} '
              f'[{b["category"]}] {b["message"]}')
        if b["affected"]:
            print("Affected", ", ".join(b["affected"]))
    else:
        print("No warnings. Check coverage and proof obligations separately.")
    if repair:
        print(repair)


if __name__ == "__main__":
    main()
