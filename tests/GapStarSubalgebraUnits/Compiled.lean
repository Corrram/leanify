import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restoring units in star subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarSubalgebraUnits/article.tex --lean tests/GapStarSubalgebraUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarSubalgebraUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarSubalgebraUnits "article.tex" "fnv1a64:999397fba0e8b642" with GapStarSubalgebraUnits.vocabulary
