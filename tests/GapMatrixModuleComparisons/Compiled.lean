import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Matrix modules and Morita equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixModuleComparisons/article.tex --lean tests/GapMatrixModuleComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixModuleComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixModuleComparisons "article.tex" "fnv1a64:1e164de95859cd88" with GapMatrixModuleComparisons.vocabulary
