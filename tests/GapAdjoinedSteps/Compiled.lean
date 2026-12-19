import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successors and predecessors at adjoined endpoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedSteps/article.tex --lean tests/GapAdjoinedSteps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedSteps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedSteps "article.tex" "fnv1a64:43452a20cb366898" with GapAdjoinedSteps.vocabulary
