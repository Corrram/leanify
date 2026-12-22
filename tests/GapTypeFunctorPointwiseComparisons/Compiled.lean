import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise products and sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeFunctorPointwiseComparisons/article.tex --lean tests/GapTypeFunctorPointwiseComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeFunctorPointwiseComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeFunctorPointwiseComparisons "article.tex" "fnv1a64:ef63142961066bb4" with GapTypeFunctorPointwiseComparisons.vocabulary
