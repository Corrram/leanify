"""Reconcile sample rows to reports and exercise the reader's refusal paths."""
from pathlib import Path
import csv, json, sys

from scan import HERE, batch_index, launch, pin, trusted

directory = Path(sys.argv[1]) if len(sys.argv)>1 else Path(".mathlib-gap/evidence")
stats = json.loads((directory/"metadata.json").read_text(encoding="utf-8"))
def rows(filename):
    with (directory/(filename+".tsv")).open(encoding="utf-8",newline="") as src:
        yield from csv.DictReader(src,delimiter="\t")

roles={}
for row in rows("articles"):
    if row["status"]!="ok": continue
    src=Path(row["article"])
    report=json.loads(src.with_suffix(".leanify.json").read_text(encoding="utf-8-sig"))
    assert row["detail"]==report["sourceHash"]==pin(src.read_bytes())
    verified=set(report["verified"])
    for r in report["claims"]:
        if r["index"] in verified:
            roles[(src.as_posix(),str(r["index"]))]=r["role"]

checked={(r["article"],r["claim"]):r["role"] for r in rows("claims")}
assert len(checked)==stats["verified"]
assert all(roles.get(k)==v for k,v in checked.items())
if "--results-only" not in stats["arguments"]:
    assert checked==roles
paths={r["name"]:r for r in rows("paths")}
tables={}
for kind in ["direct","samples","statements","frontier","statement-frontier"]:
    table={}
    for r in rows(kind):
        tag=(r["article"],r["claim"])
        n=r["name"]
        assert tag in checked and n not in table,(n,tag)
        if kind.startswith("statement"): assert checked[tag]=="statement"
        if kind=="direct": assert not paths[n]["via"]
        if kind in ["samples","direct","frontier"]:
            assert tag==(paths[n]["article"],paths[n]["claim"])
        table[n]=tag
    if kind in stats: assert stats[kind]==len(table)
    tables[kind]=table
assert tables["direct"].items() <= tables["samples"].items() <= tables["frontier"].items()
assert tables["statements"].items() <= tables["statement-frontier"].items()
assert tables["statements"].keys() <= tables["samples"].keys()

probe=directory/"negative"
probe.mkdir(exist_ok=True)
first=next(iter(checked))
args = stats["arguments"]
article_build = Path(args[args.index("--article-build")+1]) if "--article-build" in args else None
batches = batch_index(Path(args[args.index("--batch-build")+1])) if "--batch-build" in args else {}
manifest=trusted(Path(first[0]).parent,0,article_build=article_build,batches=batches)[0].split("\t")
lines=[]
for i,slot,value in [(1,2,"fnv1a64:invalid"),(2,3,"99999999"),(3,1,"NotThisArticle")]:
    fields=manifest.copy()
    fields[0], fields[slot]=str(i),value
    lines.append("\t".join(fields))
responses=launch(lines,probe)
assert {r[1] for r in responses if r[0]=="skip"}=={"1","2","3"},responses
assert not any(r[0]=="ok" for r in responses)
print(f"Verified sample provenance for {len(checked)} certified claims. All three rejection probes passed.")
