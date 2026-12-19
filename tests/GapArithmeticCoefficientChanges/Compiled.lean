import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending the values of arithmetic functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmeticCoefficientChanges/article.tex --lean tests/GapArithmeticCoefficientChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArithmeticCoefficientChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArithmeticCoefficientChanges "article.tex" "fnv1a64:9b2274b63b3f5a28" with GapArithmeticCoefficientChanges.vocabulary
