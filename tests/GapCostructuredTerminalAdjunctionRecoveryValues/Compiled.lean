import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the costructured arrow terminal adjunction comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredTerminalAdjunctionRecoveryValues/article.tex --lean tests/GapCostructuredTerminalAdjunctionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredTerminalAdjunctionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredTerminalAdjunctionRecoveryValues "article.tex" "fnv1a64:3a8f39e5143c53bf" with GapCostructuredTerminalAdjunctionRecoveryValues.vocabulary
