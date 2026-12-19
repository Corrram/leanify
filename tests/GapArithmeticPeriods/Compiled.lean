import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Determinants and periods of matrix groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmeticPeriods/article.tex --lean tests/GapArithmeticPeriods/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArithmeticPeriods.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArithmeticPeriods "article.tex" "fnv1a64:deaf4f2d37d08537" with GapArithmeticPeriods.vocabulary
