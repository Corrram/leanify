import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward cancellation comparison for shifts at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftForwardComparisonComponents/article.tex --lean tests/GapShiftForwardComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftForwardComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftForwardComparisonComponents "article.tex" "fnv1a64:c62974edb1a9180c" with GapShiftForwardComparisonComponents.vocabulary
