import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triple totalization with right association.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightTripleTotalDescent/article.tex --lean tests/GapRightTripleTotalDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightTripleTotalDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightTripleTotalDescent "article.tex" "fnv1a64:f6e33db03b7dae5b" with GapRightTripleTotalDescent.vocabulary
