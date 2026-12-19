import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting class order isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictingClassOrders/article.tex --lean tests/GapRestrictingClassOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictingClassOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictingClassOrders "article.tex" "fnv1a64:fa460c7a6b709a07" with GapRestrictingClassOrders.vocabulary
