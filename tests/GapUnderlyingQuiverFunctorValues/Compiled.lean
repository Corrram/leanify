import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A functor on the underlying quivers.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingQuiverFunctorValues/article.tex --lean tests/GapUnderlyingQuiverFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingQuiverFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingQuiverFunctorValues "article.tex" "fnv1a64:199e9c7608b85dfc" with GapUnderlyingQuiverFunctorValues.vocabulary
