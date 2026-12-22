import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the plus construction comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapPlusConstructionCompatibilityLegs/article.tex --lean tests/GapPlusConstructionCompatibilityLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPlusConstructionCompatibilityLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPlusConstructionCompatibilityLegs "article.tex" "fnv1a64:70dbba7d907969de" with GapPlusConstructionCompatibilityLegs.vocabulary
