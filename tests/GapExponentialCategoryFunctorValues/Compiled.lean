import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The exponential functor acts by postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapExponentialCategoryFunctorValues/article.tex --lean tests/GapExponentialCategoryFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExponentialCategoryFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExponentialCategoryFunctorValues "article.tex" "fnv1a64:f4cd19741a0a8ade" with GapExponentialCategoryFunctorValues.vocabulary
