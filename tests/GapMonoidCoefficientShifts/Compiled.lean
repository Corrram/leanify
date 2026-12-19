import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Backward shifts of coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidCoefficientShifts/article.tex --lean tests/GapMonoidCoefficientShifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidCoefficientShifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidCoefficientShifts "article.tex" "fnv1a64:76588578989b75b4" with GapMonoidCoefficientShifts.vocabulary
