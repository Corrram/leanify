import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial coefficients and homogenization.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinitePolynomialCoordinates/article.tex --lean tests/GapFinitePolynomialCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinitePolynomialCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinitePolynomialCoordinates "article.tex" "fnv1a64:7cc96ce046c0e0fb" with GapFinitePolynomialCoordinates.vocabulary
