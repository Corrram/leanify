import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The reverse cancellation comparison for shifts at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftReverseComparisonComponents/article.tex --lean tests/GapShiftReverseComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftReverseComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftReverseComparisonComponents "article.tex" "fnv1a64:fd931e26c8718b29" with GapShiftReverseComparisonComponents.vocabulary
