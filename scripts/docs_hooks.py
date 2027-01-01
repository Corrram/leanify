"""MkDocs hooks: links to files of the repository, and the files of the demos.

The pages in docs/ link to the examples and sources with relative paths
(`../examples/Demo/draft.tex`), which work when the Markdown is read on GitHub.
On the site those files do not exist, so the links point to GitHub instead.

The demos in docs/demo/ are finished pages (`npm run demos`). A Markdown file
among them, the report of a certificate, is a file that a demo links to: it is
served as it is, not rendered as a page of the documentation.
"""
import json
from pathlib import Path
from mkdocs.structure.files import File
from markdown.extensions.toc import slugify
import os
import posixpath
import re
import shutil

REPO = "https://github.com/Corrram/leanify"
BRANCH = "main"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LINK = re.compile(r"(\]\()(\.\./[^)\s#]+)(#[^)\s]*)?(\))")


def on_page_markdown(markdown, page, config, files):
    base = posixpath.dirname(page.file.src_uri)
    if "<!-- paper-reports -->" in markdown:
        table = ["| Paper | Definitions | Claims proved |", "| --- | ---: | ---: |"]
        for item in REPORTS["papers"]:
            url = f"https://corrram.github.io/lean-verifications/leanify/{item['slug']}/"
            report = f"https://github.com/Corrram/lean-verifications/blob/{REPORTS['revision']}/{item['report']}"
            table.append(f"| [{item['title']}]({url}) | {item['definitions']} | "
                         f"[{item['verified']} of {item['claims']}]({report}) |")
        markdown = markdown.replace("<!-- paper-reports -->", "\n".join(table))
    for key in ("definitions", "claims"):
        markdown = markdown.replace("{{xi_" + key + "}}", str(REPORTS["papers"][0][key]))
    # Existing published fragments still resolve on the landing pages.
    for old, links in MOVED.items():
        for anchor, target in links.items():
            markdown = markdown.replace(f"]({old}.md#{anchor})", f"]({target}.md#{anchor})")
        if page.file.src_uri == old + ".md":
            markdown += "\n\n" + "\n".join(
                f'<a id="{anchor}" data-moved href="../{target}/#{anchor}" hidden>Moved</a>'
                for anchor, target in links.items()) + "\n"
    # Preserve bookmarks to the earlier landing pages and home sections.
    legacy = {
        "demo": "live-demo", "glossary": "glossary-of-the-vocabulary", "libraries": "libraries not-yet",
        "pipeline": "from-the-tex-file-to-the-certificate", "quickstart": "quick-start-your-article-in-five-minutes",
        "reference": "commands-and-files", "roadmap": "status-and-next-constructions",
        "vocabularies": "vocabularies-and-models", "vocabulary": "the-vocabulary-and-words-with-several-meanings",
        "writing": "writing-for-leanify",
    }
    for old in legacy.get(page.file.src_uri[:-3], "").split():
        markdown = f'<span id="{old}" hidden></span>\n\n' + markdown
    if page.file.src_uri == "index.md":
        for old, url in [("from-a-sentence-to-a-theorem", "demo/"), ("or-point-your-agent-at-your-article", "ai/"),
                         ("where-to-go-next", "quickstart/")]:
            markdown += f'\n<a id="{old}" data-moved href="{url}" hidden>Moved</a>\n'
    if page.file.src_uri == "glossary.md":
        markdown += "\n" + "\n".join(f'<span hidden id="{field}"></span>' for field in FIELDS) + "\n"

    def repo_link(match):
        target = posixpath.normpath(posixpath.join("docs", base, match.group(2)))
        if target.startswith(".."):
            return match.group(0)
        kind = "tree" if os.path.isdir(os.path.join(ROOT, target)) else "blob"
        return f"{match.group(1)}{REPO}/{kind}/{BRANCH}/{target}{match.group(3) or ''}{match.group(4)}"

    return LINK.sub(repo_link, markdown)


SERVED = []


def on_files(files, config):
    SERVED.clear()
    prepare_docs(files, config)
    for file in list(files):
        if file.src_uri.startswith("demo/") and file.src_uri.endswith(".md"):
            files.remove(file)
            SERVED.append(file.src_uri)
    return files


def on_post_build(config):
    out = Path(config["site_dir"]) / "glossary" / "data"
    out.mkdir(parents=True, exist_ok=True)
    # A search fetches just one small index of four-character sequences, then
    # only blocks that can contain the query. Verify every hit in the browser.
    buckets = {letter: {} for letter in "abcdefghijklmnopqrstuvwxyz"}
    for i, block in enumerate(CHUNKS):
        grams = set(re.findall(r"(?=([a-z][a-z._]{3}))", " ".join(" ".join(row) for row in block).lower()))
        for gram in sorted(grams):
            buckets[gram[0]].setdefault(gram, []).append(i)
        (out / f"{i}.json").write_text(json.dumps(block, ensure_ascii=False), encoding="utf-8")
    for letter, index in buckets.items():
        (out / f"{letter}.json").write_text(json.dumps(index), encoding="utf-8")
    (out / "index.json").write_text(json.dumps(dict(fields=FIELDS, size=BLOCK_SIZE)), encoding="utf-8")
    katex = Path(ROOT, "node_modules/katex/dist/katex.min.js")
    if katex.exists():
        shutil.copyfile(katex, out.parent / "katex.min.js")
    for uri in SERVED:
        target = os.path.join(config["site_dir"], *uri.split("/"))
        os.makedirs(os.path.dirname(target), exist_ok=True)
        shutil.copyfile(os.path.join(config["docs_dir"], *uri.split("/")), target)


REPORTS = json.loads(Path(__file__).with_name("paper_reports.json").read_text(encoding="utf-8"))
MOVED = {}
BLOCK_SIZE = 800
CHUNKS = []
FIELDS = {}


def move_anchors(old, target, content):
    for heading in re.findall(r"^#{2,5} (.+)$", content, re.M):
        anchor = slugify(heading.replace("`", ""), "-")
        MOVED.setdefault(old, {})[anchor] = target


def records(markdown, field=None):
    """Read the tables without rendering a huge DOM. A delimiter in a meaning stays literal."""
    # A few generated Lean names include a newline before the closing code span.
    lines = markdown.replace("\n`) |", "`) |").splitlines()
    heading = None
    for i, line in enumerate(lines):
        if line.startswith("## "):
            field = line[3:].strip("`").lower()
        if not line.startswith("|"):
            heading = None
            continue
        if lines[i + 1:i + 2] and lines[i + 1].startswith("| ---"):
            heading = line[1:-1].strip().split(" | ")
            continue
        if line.startswith("| ---"):
            continue
        if not heading or not line.endswith("|"):
            raise ValueError(f"Broken table at {line[:100]}")
        parts = [cell.strip() for cell in line[1:-1].split(" | ", len(heading) - 1)]
        if len(parts) != len(heading):
            raise ValueError(f"Bad columns in {line[:100]}")
        yield field, [heading[0], parts[0], *[f"{h}: {v}" for h, v in zip(heading[1:], parts[1:]) if v]]


def prepare_docs(files, config):
    """Keep the original guide available to tooling. Publish its chapters separately."""
    MOVED.clear()
    CHUNKS.clear()
    FIELDS.clear()
    writing = files.get_file_from_path("writing.md")
    glossary = files.get_file_from_path("glossary.md")
    guide = writing.content_string
    start = guide.index("<!-- structured-examples:start -->")
    end = guide.index("<!-- structured-examples:end -->", start)
    # Pack small fields together, and split large fields into bounded requests.
    intro, core = glossary.content_string.split("## `core`", 1)
    for entries in (records("## `core`" + core), records(intro), records(guide[start:end], "examples")):
        for field, row in entries:
            if not CHUNKS or len(CHUNKS[-1]) == BLOCK_SIZE:
                CHUNKS.append([])
            index = FIELDS.setdefault(field, {"start": (len(CHUNKS)-1)*BLOCK_SIZE + len(CHUNKS[-1]), "count": 0})
            index["count"] += 1
            CHUNKS[-1].append([field, *row])
    guide = guide[:start] + "[Search all structured-type examples](glossary.md#examples)\n\n" + guide[end + len("<!-- structured-examples:end -->"):]
    chapters = [
        ("notation", "Notation and variables", "## Notation"),
        ("conventions", "Conventions", "## House style"),
        ("definitions", "Writing definitions", "## Definitions"),
        ("claims", "Claims and assumptions", "## Claims"),
        ("proofs", "Proofs and citations", "## Proofs"),
        ("gaps", "Known gaps", "## Known gaps"),
        ("checking", "Checking a draft", "## Checking while writing"),
    ]
    leads = {
        "notation": "Give each symbol a domain. Start with `Let $x$ be a real number.` Then introduce notation before its first use.",
        "conventions": "Set a convention once near the start. State exactly which variables a constant may depend on.",
        "definitions": r"Name the object and give its full domain. For a reciprocal, `$x\in(0,\infty)$` excludes division by zero.",
        "claims": "Make the quantifier clear. In `For every positive integer $n$, …` the domain and the scope of $n$ are explicit.",
        "proofs": "State each inference and cite the results it uses. Inspect any step Leanify cannot read before relying on the proof.",
        "gaps": "Look here when a usual sentence is not read, or read with another meaning than yours.",
        "checking": "Run `leanify check article.tex --claims --prose`. Compare the readings before and after each edit.",
    }
    positions = [guide.index("\n" + h + "\n") for _, _, h in chapters] + [len(guide)]
    for i, (name, title, _) in enumerate(chapters):
        text = guide[positions[i]:positions[i+1]]
        move_anchors("writing", name, text)
        files.append(File.generated(config, name + ".md", content=f"# {title}\n\n{leads[name]}\n\n<div data-guide></div>\n\n[Writing guide](writing.md) · [Dictionary](glossary.md)\n{text}"))
    writing.content_string = Path(ROOT, "scripts/writing-index.md").read_text(encoding="utf-8") + "\n" + guide[guide.index("### Sentence openings"):positions[0]]
    glossary.content_string = Path(ROOT, "scripts/dictionary.md").read_text(encoding="utf-8")
    for name in ("latex", "reports", "web-reader", "editors", "certificates"):
        move_anchors("reference", name, files.get_file_from_path(name+".md").content_string)
    move_anchors("libraries", "library-guide", files.get_file_from_path("library-guide.md").content_string)
    move_anchors("roadmap", "roadmap-notes", files.get_file_from_path("roadmap-notes.md").content_string)
    move_anchors("vocabulary", "field-meanings", files.get_file_from_path("field-meanings.md").content_string)
