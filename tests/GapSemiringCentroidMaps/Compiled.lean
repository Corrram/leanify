import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The centroid of a semiring.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemiringCentroidMaps/article.tex --lean tests/GapSemiringCentroidMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemiringCentroidMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemiringCentroidMaps "article.tex" "fnv1a64:c19fdbac0e384668" with GapSemiringCentroidMaps.vocabulary
