import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successive quotients for a diagonal group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalActionCoordinateDifferences/article.tex --lean tests/GapDiagonalActionCoordinateDifferences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalActionCoordinateDifferences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalActionCoordinateDifferences "article.tex" "fnv1a64:f14bed8bd3496881" with GapDiagonalActionCoordinateDifferences.vocabulary
