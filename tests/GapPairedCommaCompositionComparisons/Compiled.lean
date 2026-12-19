import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two comma composition comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedCommaCompositionComparisons/article.tex --lean tests/GapPairedCommaCompositionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedCommaCompositionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedCommaCompositionComparisons "article.tex" "fnv1a64:ec0b81e2cfa8742d" with GapPairedCommaCompositionComparisons.vocabulary
