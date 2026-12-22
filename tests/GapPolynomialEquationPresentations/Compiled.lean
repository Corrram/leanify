import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations by polynomial equations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialEquationPresentations/article.tex --lean tests/GapPolynomialEquationPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialEquationPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialEquationPresentations "article.tex" "fnv1a64:ff9d3d77aeb71623" with GapPolynomialEquationPresentations.vocabulary
