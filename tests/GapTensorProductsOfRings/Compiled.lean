import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products and finite products.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorProductsOfRings/article.tex --lean tests/GapTensorProductsOfRings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorProductsOfRings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorProductsOfRings "article.tex" "fnv1a64:a9cc7374f5aa861d" with GapTensorProductsOfRings.vocabulary
