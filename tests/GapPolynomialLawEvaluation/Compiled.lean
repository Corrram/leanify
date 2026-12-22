import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of polynomial laws on tensor products.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialLawEvaluation/article.tex --lean tests/GapPolynomialLawEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialLawEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialLawEvaluation "article.tex" "fnv1a64:5f1c886a22707569" with GapPolynomialLawEvaluation.vocabulary
