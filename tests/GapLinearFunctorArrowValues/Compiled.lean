import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The linear map on morphisms of a linear functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearFunctorArrowValues/article.tex --lean tests/GapLinearFunctorArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearFunctorArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearFunctorArrowValues "article.tex" "fnv1a64:b4d219191f5c6075" with GapLinearFunctorArrowValues.vocabulary
