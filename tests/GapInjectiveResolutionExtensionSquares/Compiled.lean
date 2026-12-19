import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The extension of an injective resolution map.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveResolutionExtensionSquares/article.tex --lean tests/GapInjectiveResolutionExtensionSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveResolutionExtensionSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveResolutionExtensionSquares "article.tex" "fnv1a64:fc921c3404afdd5c" with GapInjectiveResolutionExtensionSquares.vocabulary
