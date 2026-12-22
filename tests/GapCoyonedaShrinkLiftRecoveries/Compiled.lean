import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the shrunk coyoneda lifting comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaShrinkLiftRecoveries/article.tex --lean tests/GapCoyonedaShrinkLiftRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaShrinkLiftRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaShrinkLiftRecoveries "article.tex" "fnv1a64:a04e1e32c436e6a8" with GapCoyonedaShrinkLiftRecoveries.vocabulary
