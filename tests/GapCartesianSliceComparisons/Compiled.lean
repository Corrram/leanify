import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing functors to slice categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianSliceComparisons/article.tex --lean tests/GapCartesianSliceComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianSliceComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianSliceComparisons "article.tex" "fnv1a64:3e50c334e69310b8" with GapCartesianSliceComparisons.vocabulary
