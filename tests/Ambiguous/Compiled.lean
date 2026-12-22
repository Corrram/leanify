import Leanify.Meta

/-! # `article.tex`, compiled

A test of notation that readers read in two ways: a product after a slash (`x/2y`), a function
name before a product (`\log xy`), the exponent `-1` of a function name, `not` before `or`, text
in white and footnotes. Leanify does not choose a reading: the findings in `check.txt` say what to
write, and the forms that are read stand beside them. After editing the article, run

    lake exe leanify prepare tests/Ambiguous/article.tex --lean tests/Ambiguous/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_article Ambiguous "article.tex" "fnv1a64:15ea95c810af7c1d"
