import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of functors acting on monoid actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionFunctorCompositionValues/article.tex --lean tests/GapActionFunctorCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionFunctorCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionFunctorCompositionValues "article.tex" "fnv1a64:5d24de87ba427a49" with GapActionFunctorCompositionValues.vocabulary
