import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifts of cones and transfinite comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapStageComparisons/article.tex --lean tests/GapStageComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStageComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStageComparisons "article.tex" "fnv1a64:422bcf67d44ba607" with GapStageComparisons.vocabulary
