import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two comma projection comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedCommaProjectionComparisons/article.tex --lean tests/GapPairedCommaProjectionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedCommaProjectionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedCommaProjectionComparisons "article.tex" "fnv1a64:b305f75b6346c9a4" with GapPairedCommaProjectionComparisons.vocabulary
