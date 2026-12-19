import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjacent truncation indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjacentTruncationComparisons/article.tex --lean tests/GapAdjacentTruncationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjacentTruncationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjacentTruncationComparisons "article.tex" "fnv1a64:38faa0161c9b530d" with GapAdjacentTruncationComparisons.vocabulary
