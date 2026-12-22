import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an arrow in a restricted coslice.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedUnderArrowRecovery/article.tex --lean tests/GapRestrictedUnderArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedUnderArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedUnderArrowRecovery "article.tex" "fnv1a64:ae8cb2e76fefaacc" with GapRestrictedUnderArrowRecovery.vocabulary
