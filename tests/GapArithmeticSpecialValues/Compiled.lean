import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of the zeta and logarithm arithmetic functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmeticSpecialValues/article.tex --lean tests/GapArithmeticSpecialValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArithmeticSpecialValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArithmeticSpecialValues "article.tex" "fnv1a64:cbfdcce938f346a9" with GapArithmeticSpecialValues.vocabulary
