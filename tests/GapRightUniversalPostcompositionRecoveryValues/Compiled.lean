import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal right extensions under a target equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightUniversalPostcompositionRecoveryValues/article.tex --lean tests/GapRightUniversalPostcompositionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightUniversalPostcompositionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightUniversalPostcompositionRecoveryValues "article.tex" "fnv1a64:c332f08b72813c38" with GapRightUniversalPostcompositionRecoveryValues.vocabulary
