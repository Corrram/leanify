import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the structured arrow initial adjunction comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredInitialAdjunctionRecoveryValues/article.tex --lean tests/GapStructuredInitialAdjunctionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredInitialAdjunctionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredInitialAdjunctionRecoveryValues "article.tex" "fnv1a64:79bd4645950baf7b" with GapStructuredInitialAdjunctionRecoveryValues.vocabulary
