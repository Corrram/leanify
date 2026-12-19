import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural comparisons for binary products and coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFunctorComparisons/article.tex --lean tests/GapBinaryFunctorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFunctorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFunctorComparisons "article.tex" "fnv1a64:6ac5930043fdbd97" with GapBinaryFunctorComparisons.vocabulary
