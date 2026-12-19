import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order comparisons on finitely supported vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseOrders/article.tex --lean tests/GapSparseOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseOrders "article.tex" "fnv1a64:6e6cdc05bc91e35f" with GapSparseOrders.vocabulary
