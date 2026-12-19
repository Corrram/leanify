import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the functor on additive monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMonFunctorArrowEvaluation/article.tex --lean tests/GapAddMonFunctorArrowEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMonFunctorArrowEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMonFunctorArrowEvaluation "article.tex" "fnv1a64:55ad5decbd0b8211" with GapAddMonFunctorArrowEvaluation.vocabulary
