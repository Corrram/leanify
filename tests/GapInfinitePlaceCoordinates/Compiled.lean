import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Completions at infinite places.
Regenerate the pin with

    lake exe leanify prepare tests/GapInfinitePlaceCoordinates/article.tex --lean tests/GapInfinitePlaceCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInfinitePlaceCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInfinitePlaceCoordinates "article.tex" "fnv1a64:3a493a3c7b533c90" with GapInfinitePlaceCoordinates.vocabulary
