import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The functor of the opposite shift.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeShiftCoreValues/article.tex --lean tests/GapOppositeShiftCoreValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeShiftCoreValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeShiftCoreValues "article.tex" "fnv1a64:14ca60cb52dccc0e" with GapOppositeShiftCoreValues.vocabulary
