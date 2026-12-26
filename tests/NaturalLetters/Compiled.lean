import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of what a letter stands for (docs/writing.md, "Letters that nothing introduces"): a letter
that a claim takes up keeps its condition, juxtaposed letters are a product, and where nothing says
what a letter is, the finding in `check.txt` says how to introduce it. After editing the article, run

    lake exe leanify prepare tests/NaturalLetters/article.tex --lean tests/NaturalLetters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and six fields. -/
def NaturalLetters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "numbers", "realsets", "realfunctions", "series", "randomvariables"]

#leanify_article NaturalLetters "article.tex" "fnv1a64:d4537236a3f6b021" with NaturalLetters.vocabulary
