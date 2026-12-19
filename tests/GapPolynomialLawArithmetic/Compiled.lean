import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise arithmetic of polynomial laws.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialLawArithmetic/article.tex --lean tests/GapPolynomialLawArithmetic/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialLawArithmetic.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialLawArithmetic "article.tex" "fnv1a64:2332375f1e06c65c" with GapPolynomialLawArithmetic.vocabulary
