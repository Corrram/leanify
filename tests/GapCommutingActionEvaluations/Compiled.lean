import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commuting actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutingActionEvaluations/article.tex --lean tests/GapCommutingActionEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutingActionEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutingActionEvaluations "article.tex" "fnv1a64:c06c6ef8bb053a0f" with GapCommutingActionEvaluations.vocabulary
