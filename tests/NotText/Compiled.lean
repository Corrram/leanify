import Leanify.Meta

/-! # `article.tex`, compiled

A test of text that is not a sentence of the article (`\iffalse … \fi`, the code of
drawings and diagrams, the headings of items): it is not read, and the sentences around it
read as they do without it. `NotText.compiled : compileArticle NotText.vocab
NotText.source = some NotText.doc` is checked by the kernel from the contents of
`article.tex`. After editing the article, run

    lake exe leanify prepare tests/NotText/article.tex --lean tests/NotText/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_article NotText "article.tex" "fnv1a64:4a1e2b4bb0fa6390"
