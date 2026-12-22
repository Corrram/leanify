import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coxeter matrices.
Regenerate the pin with

    lake exe leanify prepare tests/GapNumberedCoxeterMatrices/article.tex --lean tests/GapNumberedCoxeterMatrices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNumberedCoxeterMatrices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNumberedCoxeterMatrices "article.tex" "fnv1a64:6bc5a6e438e4bfcf" with GapNumberedCoxeterMatrices.vocabulary
