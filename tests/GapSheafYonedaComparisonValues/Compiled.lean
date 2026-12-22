import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the Yoneda comparison for sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafYonedaComparisonValues/article.tex --lean tests/GapSheafYonedaComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafYonedaComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafYonedaComparisonValues "article.tex" "fnv1a64:1e25b6693646da4b" with GapSheafYonedaComparisonValues.vocabulary
