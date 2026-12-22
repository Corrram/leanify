import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the right diagonal structured arrow equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalRightProjectionUnitValues/article.tex --lean tests/GapDiagonalRightProjectionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalRightProjectionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalRightProjectionUnitValues "article.tex" "fnv1a64:883b6e1a6db2210e" with GapDiagonalRightProjectionUnitValues.vocabulary
