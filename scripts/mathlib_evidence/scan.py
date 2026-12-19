"""Read existing local certificates without importing proofs or evaluating the compiler."""
import argparse, csv, hashlib, json, os, re, subprocess, sys
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = Path(".lake/build/lib/lean")
os.chdir(ROOT)
sys.path.insert(0, str(HERE.parent))
from certify_batch import index as batch_index

def pin(raw):
    h = 0xcbf29ce484222325
    for b in raw.replace(b"\r\n", b"\n"):
        h = ((h ^ b) * 0x100000001b3) & 0xFFFFFFFFFFFFFFFF
    return f"fnv1a64:{h:016x}"

def write(file, labels, rows):
    with file.open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f, delimiter="\t", lineterminator="\n")
        out.writerow(labels.split())
        out.writerows(rows)

def trusted(dir, k, *, strict_refuted=False, results_only=False, article_build=None, batches=None):
    source = dir/"article.tex"
    data = json.loads((dir/"article.leanify.json").read_text(encoding="utf-8-sig"))
    ns = data["namespace"]
    if data["article"] != "article.tex" or not re.fullmatch(r"[a-zA-Z0-9_]+", ns):
        raise ValueError("unsupported namespace or article")
    verified = sorted(set(data["verified"]))
    if not verified:
        raise ValueError("no verified claims")
    if any(type(i) is not int or i < 0 for i in verified):
        raise ValueError("bad claim index")
    claims = {r["index"]:r for r in data["claims"]}
    if any(i not in claims or (strict_refuted and claims[i]["refuted"]) or
           claims[i]["status"] in ("unverified","refuted") for i in verified):
        raise ValueError("inconsistent report claims")
    if results_only:
        verified=[i for i in verified if claims[i]["role"]=="statement"]
        if not verified: raise ValueError("no verified results")
    p = pin(source.read_bytes())
    if data["sourceHash"] != p:
        raise ValueError("report pin mismatch")
    compiled = (dir/"Compiled.lean").read_text(encoding="utf-8-sig")
    if not re.search(r'(?m)^\s*#leanify_article\s+'+re.escape(ns)+r'\s+"article\.tex"\s+"'+re.escape(p)+'"',compiled):
        raise ValueError("source pin mismatch")
    base = BUILD / dir.name
    if article_build and (article_build / dir.name / "Certified.olean").is_file():
        base = article_build / dir.name
    files = [base/(s+".olean") for s in ("Compiled","Article","Proofs","Certified")]
    if batches and dir.name in batches:
        if ns != dir.name:
            raise ValueError("batch namespace mismatch")
        base = batches[dir.name]
        files = [base]
    if not all(f.is_file() for f in files):
        raise ValueError("incomplete build")
    times = [f.stat().st_mtime_ns for f in files]
    if times != sorted(times):
        raise ValueError("certificate predates dependency")
    defs = "|".join(d["name"] for d in data["definitions"] if not d["undefined"])
    fields = [str(k), ns, p, ",".join(map(str,verified)), defs, base.as_posix()]
    if any("\t" in v or "\n" in v for v in fields):
        raise ValueError("invalid manifest fields")
    return "\t".join(fields), p, ns, verified, {i:claims[i]["role"] for i in verified}, sum(f.stat().st_size for f in files)

def launch(lines, out):
    manifest = out/"batch.txt"
    manifest.write_text("\n".join(lines)+"\n", encoding="utf-8",newline="\n")
    proc = subprocess.run(["lean","--run",str(HERE/"Read.lean"),str(manifest)],
        env={**os.environ,"LEAN_NUM_THREADS":"1"},capture_output=True,encoding="utf-8",timeout=600)
    if proc.returncode:
        raise RuntimeError(f"lean {proc.returncode}: {proc.stderr[-700:]} {proc.stdout[-700:]}")
    return [json.loads(s) for s in proc.stdout.splitlines() if s.startswith('["')]

def execute(args):
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/".mathlib-gap") or out == ROOT/".mathlib-gap":
        raise ValueError("choose a new output directory under .mathlib-gap")
    out.mkdir(exist_ok=True,parents=True)
    names = set()
    with args.inventory.open(encoding="utf-8-sig") as src:
        for line in src:
            if args.inventory.suffix==".jsonl":
                names.add(json.loads(line)["name"])
            else:
                names.add(line.rstrip("\n").split("\t")[0])
    # TypesModel is now an import-only module. Read the actual definitions,
    # including the independent construction wrappers, from the current sources.
    library = Path("Leanify/Library")
    sources = [*library.glob("*Model.lean"), *library.glob("TypesModel/*.lean"),
               library / "TypesConstructions.lean"]
    models = sorted(BUILD / f.with_suffix(".olean") for f in sources
                    if (BUILD / f.with_suffix(".olean")).is_file())
    graph = {}
    if not args.direct_only:
        for tag,n,*used in launch(["model\t"+m.as_posix() for m in models],out):
            assert tag=="model"
            graph[n] = used
        if not graph: raise ValueError("no model declarations")
    notes = {}
    direct = {}
    frontier = {}
    statements = {}
    roles = []
    total = 0
    count = 0
    def flush(group):
        nonlocal total,count
        if not group: return
        try:
            rows = launch([v[0] for v in group.values()],out)
        except (RuntimeError,subprocess.TimeoutExpired) as e:
            if len(group) < 2:
                notes[next(iter(group))] = ("reader failed",str(e))
            else:
                items = list(group.items())
                flush(dict(items[:len(items)//2]))
                flush(dict(items[len(items)//2:]))
            return
        defs,roots,ok={},{},set()
        for tag,n,*used in rows:
            if tag=="ok": ok.add(n)
            elif tag=="skip": notes[n]=("invalid artifacts",used[0])
            elif tag.startswith("def:"): defs.setdefault(tag[4:],{})[n]=used
            elif tag.startswith("claim:"): roots.setdefault(tag[6:],{})[n]=used
        for k,(_,p,ns,ids,role,_,article) in group.items():
            if k not in ok:
                notes.setdefault(k,("missing result",""))
                continue
            assert set(roots[k])=={f"{ns}.claim{i}" for i in ids}
            notes[k]=("ok",p)
            count+=1
            total+=len(ids)
            for i in ids:
                roles.append((article,i,role[i],p))
                todo=deque((n,()) for n in roots[k][f"{ns}.claim{i}"])
                seen=set()
                while todo:
                    n,path=todo.popleft()
                    if n in seen: continue
                    seen.add(n)
                    deps = defs.get(k,{}).get(n,graph.get(n))
                    if deps is not None:
                        if not args.direct_only:
                            todo.extend((u,path+(n,)) for u in deps)
                        continue
                    if n.startswith(("Leanify.",ns+".","_private.")): continue
                    evidence=(article,i,path)
                    if not path: direct.setdefault(n,evidence)
                    if role[i]=="statement" and (n not in statements or len(path)<len(statements[n][2])):
                        statements[n]=evidence
                    if n not in frontier or len(path)<len(frontier[n][2]):
                        frontier[n]=evidence
        print(f"{count} articles, {total} verified claims, {len(names.intersection(frontier))} matching references",flush=True)
    roots = ["tests","examples"] if args.include_examples else ["tests"]
    dirs=sorted((d.parent for root in roots for d in Path(root).glob("*/Certified.lean")
                 if d.parent.match(args.pattern)),key=lambda p:p.as_posix())
    if args.limit: dirs=dirs[:args.limit]
    paths={str(i):p for i,p in enumerate(dirs)}
    batches = batch_index(args.batch_build)
    group={}
    size=0
    for k,d in paths.items():
        try:
            v=trusted(d,k,batches=batches,article_build=args.article_build,strict_refuted=args.strict_refuted,results_only=args.results_only)
        except (KeyError,ValueError,OSError) as e:
            notes[k]=("skipped",str(e))
            continue
        if len(group)>=args.batch or size+v[-1]>args.mib*2**20:
            flush(group)
            group={}
            size=0
        group[k]=(*v,(d/"article.tex").as_posix())
        size+=v[-1]
    flush(group)
    for filename,samples,include in [("samples",frontier,names),("direct",direct,names),("frontier",frontier,frontier),
                                     ("statements",statements,names),("statement-frontier",statements,statements)]:
        write(out/(filename+".tsv"),"name article claim",((n,*samples[n][:2]) for n in sorted(samples) if n in include))
    write(out/"claims.tsv","article claim role sourceHash",roles)
    write(out/"paths.tsv","name article claim via",((n,*v[:2]," -> ".join(v[2])) for n,v in sorted(frontier.items())))
    write(out/"articles.tsv","article status detail",(((paths[k]/"article.tex").as_posix(),*notes[k]) for k in paths))
    stats=dict(eligible=len(dirs),scanned=count,verified=total,skipped=len(dirs)-count,
               direct=len(names.intersection(direct)),samples=len(names.intersection(frontier)),frontier=len(frontier),
               inventory=str(args.inventory),inventory_sha256=hashlib.sha256(args.inventory.read_bytes()).hexdigest(),
               model_declarations=len(graph),lean=subprocess.check_output(["lean","--version"],text=True).strip(),
               statements=len(names.intersection(statements)),arguments=sys.argv[1:])
    (out/"metadata.json").write_text(json.dumps(stats,indent=2)+"\n",encoding="utf-8")
    print(stats)
    return 0 if count else 1

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out",type=Path,default=Path(".mathlib-gap/evidence"))
    cli.add_argument("--inventory",type=Path,default=Path(".mathlib-gap/mathlib.jsonl"))
    cli.add_argument("--article-build",type=Path,
                     help="prefer completed certificates from this trusted local Lean output directory")
    cli.add_argument("--batch-build", type=Path,
                     help="directory of trusted modules built with scripts/certify_batch.py")
    cli.add_argument("--pattern",default="*")
    cli.add_argument("--limit",type=int)
    cli.add_argument("--batch",type=int,default=96)
    cli.add_argument("--mib",type=int,default=384)
    cli.add_argument("--direct-only",action="store_true")
    cli.add_argument("--include-examples",action="store_true")
    cli.add_argument("--results-only",action="store_true",help="exclude statements of proof steps")
    cli.add_argument("--strict-refuted",action="store_true",help="exclude reports containing verified contradiction branches")
    sys.exit(execute(cli.parse_args()))
