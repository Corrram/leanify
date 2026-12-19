import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal left extensions under precomposition by an equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftUniversalPrecompositionRecoveryValues/article.tex --lean tests/GapLeftUniversalPrecompositionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftUniversalPrecompositionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftUniversalPrecompositionRecoveryValues "article.tex" "fnv1a64:3f35d16ceab187b8" with GapLeftUniversalPrecompositionRecoveryValues.vocabulary
