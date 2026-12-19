import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two comma equality comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedCommaEqualityComparisons/article.tex --lean tests/GapPairedCommaEqualityComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedCommaEqualityComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedCommaEqualityComparisons "article.tex" "fnv1a64:8da917eb3d1d1bfd" with GapPairedCommaEqualityComparisons.vocabulary
