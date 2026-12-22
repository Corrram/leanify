import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the left diagonal structured arrow equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalLeftProjectionUnitValues/article.tex --lean tests/GapDiagonalLeftProjectionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalLeftProjectionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalLeftProjectionUnitValues "article.tex" "fnv1a64:16600825a482fd27" with GapDiagonalLeftProjectionUnitValues.vocabulary
