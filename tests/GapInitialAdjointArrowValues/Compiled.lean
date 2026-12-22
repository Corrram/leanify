import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity endomorphism of the adjoint initial arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialAdjointArrowValues/article.tex --lean tests/GapInitialAdjointArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialAdjointArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialAdjointArrowValues "article.tex" "fnv1a64:1342ba8a0a8ea4d0" with GapInitialAdjointArrowValues.vocabulary
