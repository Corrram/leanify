import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Middle components of triangle comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangleFunctorComparisons/article.tex --lean tests/GapTriangleFunctorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangleFunctorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangleFunctorComparisons "article.tex" "fnv1a64:1320213ec1e65b5c" with GapTriangleFunctorComparisons.vocabulary
