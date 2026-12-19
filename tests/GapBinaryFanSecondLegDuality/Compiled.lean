import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second leg of a dualized binary fan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanSecondLegDuality/article.tex --lean tests/GapBinaryFanSecondLegDuality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanSecondLegDuality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanSecondLegDuality "article.tex" "fnv1a64:c92eceac22326fe5" with GapBinaryFanSecondLegDuality.vocabulary
