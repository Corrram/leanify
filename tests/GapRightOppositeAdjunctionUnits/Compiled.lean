import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit and counit under right opposite adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightOppositeAdjunctionUnits/article.tex --lean tests/GapRightOppositeAdjunctionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightOppositeAdjunctionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightOppositeAdjunctionUnits "article.tex" "fnv1a64:33c2ed9258e4e406" with GapRightOppositeAdjunctionUnits.vocabulary
