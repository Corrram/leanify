import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying functor of a based composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedFunctorCompositeProjection/article.tex --lean tests/GapBasedFunctorCompositeProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedFunctorCompositeProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedFunctorCompositeProjection "article.tex" "fnv1a64:ee334831b42e32b1" with GapBasedFunctorCompositeProjection.vocabulary
