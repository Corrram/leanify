import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of reindexed products.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedProductReversals/article.tex --lean tests/GapIndexedProductReversals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedProductReversals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedProductReversals "article.tex" "fnv1a64:63bcd07de4e36a90" with GapIndexedProductReversals.vocabulary
