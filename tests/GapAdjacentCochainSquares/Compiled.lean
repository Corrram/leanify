import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjacent components of cochain maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjacentCochainSquares/article.tex --lean tests/GapAdjacentCochainSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjacentCochainSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjacentCochainSquares "article.tex" "fnv1a64:3b5c90a113790643" with GapAdjacentCochainSquares.vocabulary
