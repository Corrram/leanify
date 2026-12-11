import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ordered sets with atoms (atomic, atomistic, strongly atomic and their duals), simple orders,
well-quasi-orders, order ideals and filters, cofinal and coinitial subsets, maximal chains and
antichains, orders with finite segments, unordered intervals, well-founded subsets, and maps
between ordered sets (Scott continuous, order continuous, adjoint).
Regenerate the pin with

    lake exe leanify prepare tests/GapOrders/article.tex --lean tests/GapOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrders "article.tex" "fnv1a64:a4162f987bdc27f1" with GapOrders.vocabulary
