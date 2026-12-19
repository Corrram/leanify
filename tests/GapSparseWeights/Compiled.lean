import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weighted sums and symmetric products.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseWeights/article.tex --lean tests/GapSparseWeights/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseWeights.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseWeights "article.tex" "fnv1a64:9c3b848ef4acbaef" with GapSparseWeights.vocabulary
