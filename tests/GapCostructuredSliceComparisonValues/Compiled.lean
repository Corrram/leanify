import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a costructured arrow by passing to the slice and back.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredSliceComparisonValues/article.tex --lean tests/GapCostructuredSliceComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredSliceComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredSliceComparisonValues "article.tex" "fnv1a64:4d532d1cca99a52a" with GapCostructuredSliceComparisonValues.vocabulary
