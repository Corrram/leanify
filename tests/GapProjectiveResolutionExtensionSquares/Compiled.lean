import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The extension of a projective resolution map.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveResolutionExtensionSquares/article.tex --lean tests/GapProjectiveResolutionExtensionSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveResolutionExtensionSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveResolutionExtensionSquares "article.tex" "fnv1a64:fde301211ce1438a" with GapProjectiveResolutionExtensionSquares.vocabulary
