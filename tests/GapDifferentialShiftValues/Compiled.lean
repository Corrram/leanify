import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the differential commutes with shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialShiftValues/article.tex --lean tests/GapDifferentialShiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialShiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialShiftValues "article.tex" "fnv1a64:7ae950ec273f6ae7" with GapDifferentialShiftValues.vocabulary
