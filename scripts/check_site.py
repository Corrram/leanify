"""Check built documentation, including links inside the standalone HTML readers."""
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urljoin, urlsplit

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://corrram.github.io/leanify/"


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.links = []
        self.ids = set()
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.add(values["id"])
        # reader.js addresses a marked sentence by its one-based number.
        if tag == "button" and "lm-dot" in values.get("class", "").split() and "data-sentence" in values:
            self.ids.add("sentence-" + str(int(values["data-sentence"]) + 1))
        for attr in ("href", "src"):
            if values.get(attr):
                self.links.append(values[attr])


def escaped_newlines(text):
    """Count the line breaks that a page prints as `\\n`, outside code."""
    text = re.sub(r"<(pre|code|script|style)\b.*?</\1>", "", text, flags=re.S)
    return len(re.findall(r"\\n(?![a-zA-Z])", text))


def check(site):
    errors = []
    pages = {}
    for path in site.rglob("*.html"):
        name = path.relative_to(site).as_posix()
        pages[name] = Page(path)
        if not name.startswith("demo/"):
            if path.stat().st_size > 500_000:
                errors.append(f"{name} exceeds 500 KB. Split this page or move data into the catalogue.")
            if re.search(r"<p>\s*\| |{{xi_|<!-- paper-reports -->|from pathlib import Path", path.read_text(encoding="utf-8")):
                errors.append(f"{name} has a broken table or unexpanded template")
            if escaped_newlines(path.read_text(encoding="utf-8")):
                errors.append(f"{name} prints a line break as \\n")
    for name, page in pages.items():
        for link in page.links:
            # GitHub Pages serves the same 404 document from arbitrary subdirectories.
            if name == "404.html" or link.startswith(("mailto:", "data:", "javascript:")):
                continue
            url = urljoin(BASE + name, link)
            if not url.startswith(BASE):
                continue
            parts = urlsplit(url[len(BASE):])
            target = unquote(parts.path)
            if not target or target.endswith("/"):
                target += "index.html"
            if target not in pages and not (site / target).is_file():
                errors.append(f"{name}: missing {link}")
            elif parts.fragment and target in pages and unquote(parts.fragment) not in pages[target].ids:
                errors.append(f"{name}: missing anchor {link}")
    size = (site / "search/search_index.json").stat().st_size
    if size > 1_500_000:
        errors.append("Search index exceeds 1.5 MB. Check for generated lists in the text index.")
    data = site / "glossary/data"
    meta = json.loads((data / "index.json").read_bytes())
    # Count source rows independently of the generator, including two- and four-column tables.
    raw = (ROOT / "docs/glossary.md").read_text(encoding="utf-8")
    expected = len(re.findall(r"^\|", raw, re.M)) - 2 * len(re.findall(r"^\| ---", raw, re.M))
    count = 0
    for name, field in meta["fields"].items():
        if field["start"] != count or field["count"] < 1:
            errors.append(f"Invalid index for {name}")
        count += field["count"]
    names = {urlsplit(link).fragment for link in pages["libraries/index.html"].links if "glossary/#" in link}
    if names != set(meta["fields"]) - {"examples", "bundles"}:
        errors.append("The subject browser and dictionary list different fields")
    for asset in ("demo/note/katex/katex.min.css", "glossary/katex.min.js", "javascripts/catalog.js"):
        if not (site / asset).is_file():
            errors.append(f"Missing reader asset {asset}")
    guide = (ROOT / "docs/writing.md").read_text(encoding="utf-8")
    start = guide.index("<!-- structured-examples:start -->")
    examples = guide[start:guide.index("<!-- structured-examples:end -->", start)]
    if len(re.findall(r"^\|", examples, re.M)) - 2 * examples.count("| --- | --- |") != meta["fields"]["examples"]["count"]:
        errors.append("The dictionary does not include every structured-type example")
    actual = 0
    for i in range((count + meta["size"] - 1) // meta["size"]):
        block = data / f"{i}.json"
        if block.stat().st_size > 750_000:
            errors.append(f"Oversize dictionary block {i}")
        for row in json.loads(block.read_bytes()):
            field = meta["fields"][row[0]]
            if not field["start"] <= actual < field["start"] + field["count"]:
                errors.append(f"Misplaced dictionary entry {actual}")
            actual += 1
    if actual != count or count - meta["fields"]["examples"]["count"] != expected:
        errors.append(f"Catalogue is incomplete. Expected {expected} vocabulary entries plus examples.")
    for script in ("javascripts/catalog.js", "demo/note/reader.js"):
        if (site / script).stat().st_size > 100_000:
            errors.append(f"{script} exceeds 100 KB")
    for name in ("index.html", "research/index.html", "roadmap/index.html"):
        for item in json.loads((ROOT / "scripts/paper_reports.json").read_bytes())["papers"]:
            text = (site / name).read_text(encoding="utf-8")
            if item["report"] not in text or f'{item["verified"]} of {item["claims"]}' not in text:
                errors.append(f"{name}: missing report or counts for {item['slug']}")
    print(f"{len(pages)} HTML pages, {expected} vocabulary entries, {actual-expected} examples, {size:,} bytes in search")
    if errors:
        raise SystemExit("\n".join(sorted(set(errors))))


if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else "_site"))
