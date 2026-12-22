import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lift of a shrunk functor at a chosen element.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkFunctorLiftValues/article.tex --lean tests/GapShrunkFunctorLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkFunctorLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkFunctorLiftValues "article.tex" "fnv1a64:07b54517c7933222" with GapShrunkFunctorLiftValues.vocabulary
