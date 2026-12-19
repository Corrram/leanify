import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The limit iteration extends its inductive system.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitIterationStageValues/article.tex --lean tests/GapLimitIterationStageValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitIterationStageValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitIterationStageValues "article.tex" "fnv1a64:7cb48de41d3882dc" with GapLimitIterationStageValues.vocabulary
