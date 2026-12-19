import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a monoid action in the functor category.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionAuxiliaryFunctorValues/article.tex --lean tests/GapActionAuxiliaryFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionAuxiliaryFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionAuxiliaryFunctorValues "article.tex" "fnv1a64:64f9ed66b23c4b78" with GapActionAuxiliaryFunctorValues.vocabulary
