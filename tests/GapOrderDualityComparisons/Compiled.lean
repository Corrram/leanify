import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural comparisons for order duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderDualityComparisons/article.tex --lean tests/GapOrderDualityComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderDualityComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderDualityComparisons "article.tex" "fnv1a64:b40b8c72d90af282" with GapOrderDualityComparisons.vocabulary
