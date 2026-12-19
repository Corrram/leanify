import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The zero comparison for shifts at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftZeroComparisonComponents/article.tex --lean tests/GapShiftZeroComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftZeroComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftZeroComparisonComponents "article.tex" "fnv1a64:1b29c46635d55ed2" with GapShiftZeroComparisonComponents.vocabulary
