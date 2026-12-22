import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing a structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredDualArrowRecovery/article.tex --lean tests/GapStructuredDualArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredDualArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredDualArrowRecovery "article.tex" "fnv1a64:c795e2d6897b810f" with GapStructuredDualArrowRecovery.vocabulary
