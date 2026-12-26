import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of wordings that readers take in two ways (docs/writing.md, "Natural wordings",
"Statements made of statements" and "Letters that nothing introduces"). Leanify does not choose
a reading: the findings in `check.txt` say what to write, and wordings that are read stand beside
them. After editing the article, run

    lake exe leanify prepare tests/NaturalRefused/article.tex --lean tests/NaturalRefused/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and six fields. -/
def NaturalRefused.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "polynomials", "calculus"]

#leanify_article NaturalRefused "article.tex" "fnv1a64:13b6379db22ed3b1" with NaturalRefused.vocabulary
