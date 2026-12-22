import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions and projections supported on one coordinate.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroCoordinateRetractions/article.tex --lean tests/GapZeroCoordinateRetractions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroCoordinateRetractions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroCoordinateRetractions "article.tex" "fnv1a64:4ea761d934db1035" with GapZeroCoordinateRetractions.vocabulary
