import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products from real coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexCoordinateProducts/article.tex --lean tests/GapComplexCoordinateProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexCoordinateProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexCoordinateProducts "article.tex" "fnv1a64:00ea6f886c8d7408" with GapComplexCoordinateProducts.vocabulary
