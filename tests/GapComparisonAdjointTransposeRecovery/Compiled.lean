import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition for the left adjoint of the comparison functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonAdjointTransposeRecovery/article.tex --lean tests/GapComparisonAdjointTransposeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonAdjointTransposeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonAdjointTransposeRecovery "article.tex" "fnv1a64:8ff2734141a4c532" with GapComparisonAdjointTransposeRecovery.vocabulary
