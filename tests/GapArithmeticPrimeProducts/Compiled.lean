import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prime products and coefficients at powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmeticPrimeProducts/article.tex --lean tests/GapArithmeticPrimeProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArithmeticPrimeProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArithmeticPrimeProducts "article.tex" "fnv1a64:0ba4337ddb6cd6ba" with GapArithmeticPrimeProducts.vocabulary
