import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the functor on monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonFunctorArrowEvaluation/article.tex --lean tests/GapMonFunctorArrowEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonFunctorArrowEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonFunctorArrowEvaluation "article.tex" "fnv1a64:f4008feadaefdb33" with GapMonFunctorArrowEvaluation.vocabulary
