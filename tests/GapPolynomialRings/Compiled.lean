import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): polynomials over a ring of the article: erasing and replacing coefficients, the quotient by the indeterminate, reflection and contraction, trailing monic polynomials, the cancellation of leading terms, root sets, the annihilating polynomial, the sets of coefficients and of roots of an element, the supremum norm, Bernstein, Chebyshev and Dickson polynomials, Euclidean division over a field.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialRings/article.tex --lean tests/GapPolynomialRings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialRings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialRings "article.tex" "fnv1a64:6d964c0d63d5b245" with GapPolynomialRings.vocabulary
