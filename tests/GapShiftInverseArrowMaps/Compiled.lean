import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse arrow map of a shift equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftInverseArrowMaps/article.tex --lean tests/GapShiftInverseArrowMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftInverseArrowMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftInverseArrowMaps "article.tex" "fnv1a64:a5ef46b4e59d88f4" with GapShiftInverseArrowMaps.vocabulary
