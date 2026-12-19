import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an indexed element from a coproduct in sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentSumCofanRecovery/article.tex --lean tests/GapDependentSumCofanRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentSumCofanRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentSumCofanRecovery "article.tex" "fnv1a64:2982ce49598c846f" with GapDependentSumCofanRecovery.vocabulary
