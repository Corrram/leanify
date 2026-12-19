import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal left extensions under a target equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftUniversalPostcompositionRecoveryValues/article.tex --lean tests/GapLeftUniversalPostcompositionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftUniversalPostcompositionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftUniversalPostcompositionRecoveryValues "article.tex" "fnv1a64:df0ef42bf8ccea53" with GapLeftUniversalPostcompositionRecoveryValues.vocabulary
