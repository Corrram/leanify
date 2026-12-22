import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right unit map of a product fan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanRightUnitMaps/article.tex --lean tests/GapBinaryFanRightUnitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanRightUnitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanRightUnitMaps "article.tex" "fnv1a64:501e4933661d6466" with GapBinaryFanRightUnitMaps.vocabulary
