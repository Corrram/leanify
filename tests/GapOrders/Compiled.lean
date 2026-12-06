import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ordered sets with atoms (atomic, atomistic, strongly atomic and their duals), simple orders,
well-quasi-orders, order ideals and filters, cofinal and coinitial subsets, maximal chains and
antichains.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrders/article.tex --lean tests/GapOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrders "article.tex" "fnv1a64:d850cba3b4ffb131" with GapOrders.vocabulary
