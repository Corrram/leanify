import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): classes of an order and a multiplication, an addition or a scalar multiplication (monotone, strictly monotone and order-reflecting multiplication), order-cancellable elements, successors by adding one and the reductions of an element modulo a period.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdered3/article.tex --lean tests/GapOrdered3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdered3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdered3 "article.tex" "fnv1a64:59fb321797ab3430" with GapOrdered3.vocabulary
