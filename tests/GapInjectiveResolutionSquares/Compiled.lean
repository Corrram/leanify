import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Injective resolution comparison maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveResolutionSquares/article.tex --lean tests/GapInjectiveResolutionSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveResolutionSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveResolutionSquares "article.tex" "fnv1a64:ccb8dd57c1ca36f1" with GapInjectiveResolutionSquares.vocabulary
