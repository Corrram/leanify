import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition by the comonad comparison adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadComparisonTransposeRecovery/article.tex --lean tests/GapComonadComparisonTransposeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadComparisonTransposeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadComparisonTransposeRecovery "article.tex" "fnv1a64:c6a3fd31acc0ebb5" with GapComonadComparisonTransposeRecovery.vocabulary
