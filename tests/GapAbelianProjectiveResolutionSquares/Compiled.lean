import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projective resolution comparison maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianProjectiveResolutionSquares/article.tex --lean tests/GapAbelianProjectiveResolutionSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianProjectiveResolutionSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianProjectiveResolutionSquares "article.tex" "fnv1a64:f8a1195db5dab94d" with GapAbelianProjectiveResolutionSquares.vocabulary
