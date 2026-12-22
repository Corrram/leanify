import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rooted trees and well-orders.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootedOrderData/article.tex --lean tests/GapRootedOrderData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootedOrderData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootedOrderData "article.tex" "fnv1a64:8c71b349bbeb3fce" with GapRootedOrderData.vocabulary
