import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order correspondences for subrepresentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubrepresentationOrders/article.tex --lean tests/GapSubrepresentationOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubrepresentationOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubrepresentationOrders "article.tex" "fnv1a64:dc6537c16fbd99e8" with GapSubrepresentationOrders.vocabulary
