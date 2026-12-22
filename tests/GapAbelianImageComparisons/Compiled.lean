import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing images.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianImageComparisons/article.tex --lean tests/GapAbelianImageComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianImageComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianImageComparisons "article.tex" "fnv1a64:8661b635349c047f" with GapAbelianImageComparisons.vocabulary
