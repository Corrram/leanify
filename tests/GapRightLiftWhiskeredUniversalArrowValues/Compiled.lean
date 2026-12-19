import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal map from absolute universality of a right lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftWhiskeredUniversalArrowValues/article.tex --lean tests/GapRightLiftWhiskeredUniversalArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftWhiskeredUniversalArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftWhiskeredUniversalArrowValues "article.tex" "fnv1a64:e5385bd2756638c2" with GapRightLiftWhiskeredUniversalArrowValues.vocabulary
