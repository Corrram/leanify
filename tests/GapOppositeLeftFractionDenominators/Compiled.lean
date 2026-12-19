import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting a denominator from the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeLeftFractionDenominators/article.tex --lean tests/GapOppositeLeftFractionDenominators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeLeftFractionDenominators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeLeftFractionDenominators "article.tex" "fnv1a64:e151909e35a7136b" with GapOppositeLeftFractionDenominators.vocabulary
