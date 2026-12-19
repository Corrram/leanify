import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying a right action.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurriedRightActions/article.tex --lean tests/GapCurriedRightActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurriedRightActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurriedRightActions "article.tex" "fnv1a64:087c170d67863e99" with GapCurriedRightActions.vocabulary
