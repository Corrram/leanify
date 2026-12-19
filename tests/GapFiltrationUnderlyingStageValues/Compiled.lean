import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects in the filtration diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiltrationUnderlyingStageValues/article.tex --lean tests/GapFiltrationUnderlyingStageValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiltrationUnderlyingStageValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiltrationUnderlyingStageValues "article.tex" "fnv1a64:438d51c2e5c0295e" with GapFiltrationUnderlyingStageValues.vocabulary
