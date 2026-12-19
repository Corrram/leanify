"""Queue two compares public data declarations with actual Leanify references.

Run scripts/mathlib_gap.py first. Use --reuse to read a previously extracted
constructors.jsonl from the same Mathlib checkout. No ledger decisions are changed.
"""
import argparse
import collections
import csv
import json
from pathlib import Path
import subprocess

import mathlib_gap as gap


def read_tsv(path):
    with open(path, encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def unique(rows):
    by_name = {}
    for row in rows:
        name = row["name"]
        if name in by_name:
            raise ValueError(f"duplicate inventory entry {name}")
        by_name[name] = row
    return by_name


def write_tsv(path, fields, records):
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, delimiter="\t",
                                lineterminator="\n", extrasaction="ignore")
        writer.writeheader()
        writer.writerows(records)


def inventory(raw, constructors, references, decisions, technical):
    """Classify every name once, keeping the first ledger's reason and decision."""
    declarations = unique(raw + constructors)
    classes = {r["name"] for r in raw if r["kind"] == "class"}
    for r in raw:
        classes.update(r["shape"].get("classes", []))
    if (decisions.keys() | technical.keys()) - declarations.keys():
        raise ValueError("the ledger and the inventory are from different scans")
    if decisions.keys() & technical.keys():
        raise ValueError("technical names must not overlap ledger decisions")
    if (decisions.keys() | technical.keys()) & references:
        raise ValueError("the ledger still lists names reached by the model")
    records = []
    for name, row in declarations.items():
        parent = row.get("parent", "")
        prior = decisions.get(name, {})
        reason = technical.get(name, {}).get("reason") or row.get("implementationKind")
        if row.get("inductiveHelper"):
            reason = "generated"
        shape = "constructor" if parent else gap.classify(row, classes)
        status = prior.get("status", "")
        if reason in ("unsafe", "generated", "metaprogram"):
            group = reason
        elif parent:
            group = "constructor"
        elif not shape:
            group = "analysis-error" if "error" in row["shape"] else "instance-related"
        elif status == "skip" and not prior.get("note"):
            group = "unexplained-skip"
        elif status:
            group = status
        elif name not in references:
            # The first join also admits correspondences documented in the glossary.
            group = "glossary"
        else:
            group = "model"
        records.append(dict(name=name, module=row["module"], group=group, shape=shape or row["kind"],
                            parent=parent, uses=int(row["uses"]), curated=prior.get("curated", ""),
                            decision=status or technical.get(name, {}).get("unfiltered_status", ""),
                            model="yes" if name in references else "no"))
    return records


GROUPS = ["open", "stuck", "blocked", "unexplained-skip", "glossary", "constructor",
          "skip", "done", "analysis-error", "instance-related", "generated", "metaprogram",
          "unsafe", "model"]
FIELDS = ["rank", "group", "name", "module", "shape", "uses", "curated", "decision", "parent", "model"]


def ranked(records):
    ordered = sorted(records, key=lambda x: (not x["curated"], GROUPS.index(x["group"]),
                                             -x["uses"], x["name"]))
    return [dict(row, rank=i) for i, row in enumerate(ordered, 1)]


def generate(raw, constructors, references, decisions, technical, target, summary, evidence=None,
             metadata=None, reviews=None):
    records = inventory(raw, constructors, references, decisions, technical)
    reviews = reviews or {}
    by_name = unique(constructors)
    for name, note in reviews.items():
        if (name not in by_name or note["module"] != by_name[name]["module"]
                or not note["reason"].strip()):
            raise ValueError(f"invalid constructor review for {name}")
    fields = FIELDS
    if evidence is not None:
        fields = FIELDS[:-1] + ["article", "claim", "model"]
        for r in records:
            sample = evidence.get(r["name"])
            if sample:
                r.update(article=sample["article"], claim=sample["claim"])
    queue = ranked(r for r in records if r["model"] == "no")
    counts = collections.Counter(r["group"] for r in queue)
    target.mkdir(exist_ok=True, parents=True)
    write_tsv(target / "constructions.tsv", fields, queue)
    constructors_by_name = [r for r in records if r["parent"]]
    for r in constructors_by_name:
        r["review"] = reviews.get(r["name"], {}).get("reason", "")
        r["parent_model"] = "yes" if r["parent"] in references else "no"
        r["evidence"] = ("unchecked" if evidence is None else
                         "verified" if r["name"] in evidence else "unwitnessed")
    write_tsv(target / "constructors.tsv",
              ["name", "parent", "module", "uses", "parent_model", "model",
               "article", "claim", "review", "evidence"],
              sorted(constructors_by_name, key=lambda x: (-x["uses"], x["name"])))
    lines = ["# Mathlib constructions to review", "",
             "The [second queue](../mathlib-gap/constructions.tsv) includes every public data",
             "declaration in this scan without a reference traced from the Leanify model.",
             "It keeps earlier decisions, including intentional skips, available for review.",
             "", "| Inventory | Scanned | Model reference | No model reference |",
             "| --- | ---: | ---: | ---: |"]
    for title, part in [("First inventory", raw), ("Additional data constructors", constructors),
                        ("Total", raw + constructors)]:
        hit = sum(r["name"] in references for r in part)
        lines.append(f"| {title} | {len(part)} | {hit} | {len(part) - hit} |")
    lines += ["", "The [constructor checklist](../mathlib-gap/constructors.tsv) retains all",
              f"{len(constructors)} constructors. A parent type can be available even when its",
              "constructor has no independent reading. The last column tracks statement evidence."]
    if evidence is not None:
        lines += ["", "| Constructor status | Verified statement | No statement found |",
                  "| --- | ---: | ---: |"]
        for flag, label in [("yes", "Model reference"), ("no", "No model reference")]:
            group = [r for r in constructors_by_name if r["model"] == flag]
            verified = sum(r["evidence"] == "verified" for r in group)
            lines.append(f"| {label} | {verified} | {len(group) - verified} |")
    if reviews:
        pending = sum(r["model"] == "no" and bool(r["review"]) for r in constructors_by_name)
        lines += ["", f"Of the constructors without a model reference, {pending} have",
                  "[review notes](../mathlib-gap/constructor-reviews.tsv) explaining why they",
                  "do not need a separate reading. They remain in the queue and receive no coverage credit."]
    lines += ["", "| Queue group | Rows |", "| --- | ---: |"]
    lines.extend(f"| {g} | {counts[g]} |" for g in GROUPS if counts[g])
    lines += ["", "## How to read the queue", "",
              "Each row names one declaration. Several declarations can express the same mathematics.",
              "A model reference shows that Leanify uses the declaration. Only a verified article",
              "claim supplies certification evidence. Missing a reference can mean that the author",
              "can express the construction using simpler terms or another equivalent declaration.",
              "", "The first inventory includes definitions, structures, classes, inductive types and",
              "opaque declarations in the mathematical folders. This queue also checks public data",
              "constructors separately from their parent types. It excludes proof constructors,",
              "theorems, private declarations, auxiliary recursors and deprecated names under the",
              "same rules as the [inventory](../mathlib-gap/README.md).",
              "", "The first ledger omits instance-related entries, including class parents. They",
              "are retained here. The glossary group records correspondences documented in prose",
              "without a traced model reference. Technical rows remain visible but have low priority.",
              "The decision column preserves the original status. See the [ledger](../mathlib-gap/ledger.tsv)",
              "for the notes. Unexplained skips have no note.",
              "", "The rank puts curated entries first, then groups in the order above. Within each",
              "group it favors declarations mentioned by more Mathlib signatures, breaking ties by name."]
    if evidence is not None:
        missing = ranked(r for r in records if r["name"] not in evidence)
        both = sum(r["model"] == "no" for r in missing)
        write_tsv(target / "witnesses.tsv", ["name", "article", "claim"],
                  (r for r in records if r["name"] in evidence))
        write_tsv(target / "unwitnessed.tsv", FIELDS, missing)
        lines += ["", "## Verified statements", "",
                  f"The supplied statement scan found [witnesses](../mathlib-gap/witnesses.tsv) for {len(records) - len(missing)} names.",
                  f"The [evidence queue](../mathlib-gap/unwitnessed.tsv) lists all {len(missing)} names",
                  "without a witness in that scan, including declarations already used by the model.",
                  f"Of those, {both} also lack a model reference. The remaining {len(missing) - both}",
                  "have a model reference and need an example or further investigation.",
                  "Missing evidence is relative to the articles scanned and their built artifacts.",
                  "The article and claim columns identify a sample verified statement by its zero-based index.",
                  "See the [statement scanner](../scripts/mathlib_evidence/README.md) for limitations."]
    if metadata is not None:
        lines += ["", f"The scan read {metadata['verified']} verified claims across {metadata['scanned']}",
                  f"of {metadata['eligible']} candidate articles and skipped {metadata['skipped']}.",
                  "These figures describe the available build at the time of the scan."]
    lines += ["", "Regenerate after running `python scripts/mathlib_gap.py` with",
              "`python scripts/mathlib_queue.py`. Use `--reuse` for the same cached inventory.", ""]
    if evidence is not None:
        lines += ["To include verified statements, follow the [scan instructions](../scripts/mathlib_evidence/README.md)",
                  "and append `--evidence .mathlib-gap/evidence/statement-frontier.tsv`.", ""]
    summary.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"{len(records)} declarations, {len(queue)} without a model reference")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse", action="store_true")
    parser.add_argument("--evidence", type=Path, help="TSV with one witnessed name per row")
    args = parser.parse_args()
    base = Path(gap.RAW)
    ctors = base / "constructors.jsonl"
    if not args.reuse:
        subprocess.run(["lake", "exe", "mathlibgap", "constructors", str(ctors)],
                       cwd=gap.ROOT, check=True)
    evidence = None if args.evidence is None else unique(read_tsv(args.evidence))
    metadata = None
    if args.evidence:
        info = args.evidence.with_name("metadata.json")
        if info.exists():
            metadata = json.loads(info.read_text(encoding="utf-8"))
    generate(gap.read_jsonl(base / "mathlib.jsonl"), gap.read_jsonl(ctors),
             {r["name"] for r in gap.read_jsonl(base / "leanify.jsonl")},
             unique(read_tsv(gap.LEDGER) + read_tsv(gap.BLOCKED)),
             unique(read_tsv(base / "technical.tsv")), Path(gap.LEDGER).parent,
             Path(gap.SUMMARY).with_name("mathlib-queue.md"), evidence, metadata,
             unique(read_tsv(Path(gap.LEDGER).with_name("constructor-reviews.tsv"))))


if __name__ == "__main__":
    main()
