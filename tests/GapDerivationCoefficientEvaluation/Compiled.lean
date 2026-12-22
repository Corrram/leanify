import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentiating coefficients of polynomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivationCoefficientEvaluation/article.tex --lean tests/GapDerivationCoefficientEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivationCoefficientEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivationCoefficientEvaluation "article.tex" "fnv1a64:27ef5ada1f8a83b0" with GapDerivationCoefficientEvaluation.vocabulary
