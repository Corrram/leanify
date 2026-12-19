import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The external product on the diagonal.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalTensorComparisons/article.tex --lean tests/GapDiagonalTensorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalTensorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalTensorComparisons "article.tex" "fnv1a64:ac5da493e16edd0c" with GapDiagonalTensorComparisons.vocabulary
