import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The common denominator of two right fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightFractionCommonDenominator/article.tex --lean tests/GapRightFractionCommonDenominator/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightFractionCommonDenominator.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightFractionCommonDenominator "article.tex" "fnv1a64:b13414be089c1fe3" with GapRightFractionCommonDenominator.vocabulary
