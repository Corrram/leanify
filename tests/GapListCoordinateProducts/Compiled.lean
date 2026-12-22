import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in products of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapListCoordinateProducts/article.tex --lean tests/GapListCoordinateProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListCoordinateProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListCoordinateProducts "article.tex" "fnv1a64:b48a2f9b3d473b72" with GapListCoordinateProducts.vocabulary
