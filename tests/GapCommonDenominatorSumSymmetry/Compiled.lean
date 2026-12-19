import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Symmetry of addition with a common denominator.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommonDenominatorSumSymmetry/article.tex --lean tests/GapCommonDenominatorSumSymmetry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommonDenominatorSumSymmetry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommonDenominatorSumSymmetry "article.tex" "fnv1a64:fba764307e1efea8" with GapCommonDenominatorSumSymmetry.vocabulary
