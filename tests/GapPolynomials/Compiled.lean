import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): polynomials over a ring that the article binds (`Polynomial R`): arithmetic, degree, coefficients, division, roots, cyclotomic and factorial polynomials, the minimal polynomial.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomials/article.tex --lean tests/GapPolynomials/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomials.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomials "article.tex" "fnv1a64:db056bb5d9ae3a95" with GapPolynomials.vocabulary
