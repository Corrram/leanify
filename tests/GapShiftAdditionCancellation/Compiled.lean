import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for a sum of shifts followed by its inverse.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftAdditionCancellation/article.tex --lean tests/GapShiftAdditionCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftAdditionCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftAdditionCancellation "article.tex" "fnv1a64:af3dcd2005d81a65" with GapShiftAdditionCancellation.vocabulary
