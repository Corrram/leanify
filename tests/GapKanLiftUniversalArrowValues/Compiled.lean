import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal arrow of a left Kan lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapKanLiftUniversalArrowValues/article.tex --lean tests/GapKanLiftUniversalArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKanLiftUniversalArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKanLiftUniversalArrowValues "article.tex" "fnv1a64:9dc1a5a9ed3f0042" with GapKanLiftUniversalArrowValues.vocabulary
