import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the opposite composable arrow comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposableArrowsOppositeComparisonInverses/article.tex --lean tests/GapComposableArrowsOppositeComparisonInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposableArrowsOppositeComparisonInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposableArrowsOppositeComparisonInverses "article.tex" "fnv1a64:1c9c562edc6eb147" with GapComposableArrowsOppositeComparisonInverses.vocabulary
