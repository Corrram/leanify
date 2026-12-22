import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Advancing the solution coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearRecurrenceSteps/article.tex --lean tests/GapLinearRecurrenceSteps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearRecurrenceSteps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearRecurrenceSteps "article.tex" "fnv1a64:c6fde0f834cb95fd" with GapLinearRecurrenceSteps.vocabulary
