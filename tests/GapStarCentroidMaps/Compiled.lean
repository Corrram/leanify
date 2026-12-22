import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The center of a star ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarCentroidMaps/article.tex --lean tests/GapStarCentroidMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarCentroidMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarCentroidMaps "article.tex" "fnv1a64:00577db95ef43acc" with GapStarCentroidMaps.vocabulary
