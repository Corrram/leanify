import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying unit of the adjunction on sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousSheafAdjunctionUnits/article.tex --lean tests/GapContinuousSheafAdjunctionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousSheafAdjunctionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousSheafAdjunctionUnits "article.tex" "fnv1a64:f5fc3a1640231fec" with GapContinuousSheafAdjunctionUnits.vocabulary
