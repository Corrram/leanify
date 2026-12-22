import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cones, orders and algebraic structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraOrders/article.tex --lean tests/GapAlgebraOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraOrders "article.tex" "fnv1a64:965a9581daadaf6f" with GapAlgebraOrders.vocabulary
