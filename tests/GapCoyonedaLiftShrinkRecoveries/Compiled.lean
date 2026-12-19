import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the lifted coyoneda shrinking comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaLiftShrinkRecoveries/article.tex --lean tests/GapCoyonedaLiftShrinkRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaLiftShrinkRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaLiftShrinkRecoveries "article.tex" "fnv1a64:123b4ab30de06ad3" with GapCoyonedaLiftShrinkRecoveries.vocabulary
