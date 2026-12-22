import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection from a swapped binary fan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanSwapProjections/article.tex --lean tests/GapBinaryFanSwapProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanSwapProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanSwapProjections "article.tex" "fnv1a64:ea1d451847a72672" with GapBinaryFanSwapProjections.vocabulary
