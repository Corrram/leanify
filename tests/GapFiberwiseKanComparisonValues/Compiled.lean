import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the fiberwise colimit comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberwiseKanComparisonValues/article.tex --lean tests/GapFiberwiseKanComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberwiseKanComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberwiseKanComparisonValues "article.tex" "fnv1a64:a79d052ee9314baf" with GapFiberwiseKanComparisonValues.vocabulary
