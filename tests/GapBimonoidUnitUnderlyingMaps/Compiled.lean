import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying map of the bimonoid comparison unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimonoidUnitUnderlyingMaps/article.tex --lean tests/GapBimonoidUnitUnderlyingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimonoidUnitUnderlyingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimonoidUnitUnderlyingMaps "article.tex" "fnv1a64:ede5ef4288cb4f95" with GapBimonoidUnitUnderlyingMaps.vocabulary
