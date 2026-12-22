import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions, relative orders and finite elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraActionsOrder/article.tex --lean tests/GapAlgebraActionsOrder/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraActionsOrder.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraActionsOrder "article.tex" "fnv1a64:da706a0460f9f4df" with GapAlgebraActionsOrder.vocabulary
