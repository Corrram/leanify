import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cone of a right extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanLegs/article.tex --lean tests/GapRightKanLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanLegs "article.tex" "fnv1a64:eff1b502b29d1fdd" with GapRightKanLegs.vocabulary
