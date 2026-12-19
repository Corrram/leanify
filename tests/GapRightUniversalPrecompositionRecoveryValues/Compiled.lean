import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal right extensions under precomposition by an equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightUniversalPrecompositionRecoveryValues/article.tex --lean tests/GapRightUniversalPrecompositionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightUniversalPrecompositionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightUniversalPrecompositionRecoveryValues "article.tex" "fnv1a64:72d490fde9f6d4d3" with GapRightUniversalPrecompositionRecoveryValues.vocabulary
