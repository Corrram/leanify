import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a functor after lifting the target universe.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedFunctorCategoryValues/article.tex --lean tests/GapLiftedFunctorCategoryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedFunctorCategoryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedFunctorCategoryValues "article.tex" "fnv1a64:274893b2194a69c5" with GapLiftedFunctorCategoryValues.vocabulary
