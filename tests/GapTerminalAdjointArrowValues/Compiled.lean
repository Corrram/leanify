import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity endomorphism of the adjoint terminal arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalAdjointArrowValues/article.tex --lean tests/GapTerminalAdjointArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalAdjointArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalAdjointArrowValues "article.tex" "fnv1a64:922b45d8337c1610" with GapTerminalAdjointArrowValues.vocabulary
