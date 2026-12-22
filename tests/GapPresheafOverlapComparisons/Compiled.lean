import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equal restrictions to the overlap product.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafOverlapComparisons/article.tex --lean tests/GapPresheafOverlapComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafOverlapComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafOverlapComparisons "article.tex" "fnv1a64:97f06041502708d5" with GapPresheafOverlapComparisons.vocabulary
