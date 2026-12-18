import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting tags on a box prepartition.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoxCoordinatesData/article.tex --lean tests/GapBoxCoordinatesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoxCoordinatesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoxCoordinatesData "article.tex" "fnv1a64:1e6074538dd98325" with GapBoxCoordinatesData.vocabulary
