import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial evaluation and extension of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialTensorCoordinates/article.tex --lean tests/GapPolynomialTensorCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialTensorCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialTensorCoordinates "article.tex" "fnv1a64:44c5e00837d9ee22" with GapPolynomialTensorCoordinates.vocabulary
