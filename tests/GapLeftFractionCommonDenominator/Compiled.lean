import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The common denominator of two left fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionCommonDenominator/article.tex --lean tests/GapLeftFractionCommonDenominator/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionCommonDenominator.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionCommonDenominator "article.tex" "fnv1a64:30669623bbfb7711" with GapLeftFractionCommonDenominator.vocabulary
