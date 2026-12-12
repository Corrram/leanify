"""MkDocs hooks: links to files of the repository, and the files of the demos.

The pages in docs/ link to the examples and sources with relative paths
(`../examples/Demo/draft.tex`), which work when the Markdown is read on GitHub.
On the site those files do not exist, so the links point to GitHub instead.

The demos in docs/demo/ are finished pages (`npm run demos`). A Markdown file
among them, the report of a certificate, is a file that a demo links to: it is
served as it is, not rendered as a page of the documentation.
"""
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
    for file in list(files):
        if file.src_uri.startswith("demo/") and file.src_uri.endswith(".md"):
            files.remove(file)
            SERVED.append(file.src_uri)
    return files


def on_post_build(config):
    for uri in SERVED:
        target = os.path.join(config["site_dir"], *uri.split("/"))
        os.makedirs(os.path.dirname(target), exist_ok=True)
        shutil.copyfile(os.path.join(config["docs_dir"], *uri.split("/")), target)
