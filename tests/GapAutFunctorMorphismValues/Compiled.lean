import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action of a functor on the automorphism monoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapAutFunctorMorphismValues/article.tex --lean tests/GapAutFunctorMorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAutFunctorMorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAutFunctorMorphismValues "article.tex" "fnv1a64:432ebce28d3bb6b1" with GapAutFunctorMorphismValues.vocabulary
