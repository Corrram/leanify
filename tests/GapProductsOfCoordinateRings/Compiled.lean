import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinate rings of disjoint unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductsOfCoordinateRings/article.tex --lean tests/GapProductsOfCoordinateRings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductsOfCoordinateRings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductsOfCoordinateRings "article.tex" "fnv1a64:5b6c3804750ef3fb" with GapProductsOfCoordinateRings.vocabulary
