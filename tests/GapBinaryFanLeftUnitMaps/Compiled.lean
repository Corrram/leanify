import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left unit map of a product fan.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanLeftUnitMaps/article.tex --lean tests/GapBinaryFanLeftUnitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanLeftUnitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanLeftUnitMaps "article.tex" "fnv1a64:4833a70226f8e5f0" with GapBinaryFanLeftUnitMaps.vocabulary
