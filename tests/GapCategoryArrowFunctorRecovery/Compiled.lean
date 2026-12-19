import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an ordinary functor from its bundled arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryArrowFunctorRecovery/article.tex --lean tests/GapCategoryArrowFunctorRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryArrowFunctorRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryArrowFunctorRecovery "article.tex" "fnv1a64:be769db1247bfc87" with GapCategoryArrowFunctorRecovery.vocabulary
