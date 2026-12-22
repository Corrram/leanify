import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first leg of a mapped binary fan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanMappedFirstLegs/article.tex --lean tests/GapBinaryFanMappedFirstLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanMappedFirstLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanMappedFirstLegs "article.tex" "fnv1a64:b5af88dea789d6b9" with GapBinaryFanMappedFirstLegs.vocabulary
