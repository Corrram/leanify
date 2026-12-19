import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial differential coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialDifferentialCoordinates/article.tex --lean tests/GapPolynomialDifferentialCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialDifferentialCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialDifferentialCoordinates "article.tex" "fnv1a64:e7f612b13c5b07f3" with GapPolynomialDifferentialCoordinates.vocabulary
