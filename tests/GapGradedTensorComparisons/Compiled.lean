import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of graded objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTensorComparisons/article.tex --lean tests/GapGradedTensorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTensorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTensorComparisons "article.tex" "fnv1a64:ef81e95c13d12664" with GapGradedTensorComparisons.vocabulary
