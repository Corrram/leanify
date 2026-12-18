import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical comparisons to the zero object.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroComparisons/article.tex --lean tests/GapZeroComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroComparisons "article.tex" "fnv1a64:12c4322a51addcf9" with GapZeroComparisons.vocabulary
