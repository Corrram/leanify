import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The monoidal evaluation comparison for shifts at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftMonoidalComparisonComponents/article.tex --lean tests/GapShiftMonoidalComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftMonoidalComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftMonoidalComparisonComponents "article.tex" "fnv1a64:0b6fc29faa267f81" with GapShiftMonoidalComparisonComponents.vocabulary
