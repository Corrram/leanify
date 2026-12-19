import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the costructured postcomposition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredPostMapComparisonValues/article.tex --lean tests/GapCostructuredPostMapComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredPostMapComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredPostMapComparisonValues "article.tex" "fnv1a64:7b45b11ab10c3b9f" with GapCostructuredPostMapComparisonValues.vocabulary
