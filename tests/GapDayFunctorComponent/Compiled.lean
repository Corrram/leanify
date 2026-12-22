import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a morphism between functors equipped for Day convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayFunctorComponent/article.tex --lean tests/GapDayFunctorComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayFunctorComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayFunctorComponent "article.tex" "fnv1a64:b69583774a0da83a" with GapDayFunctorComponent.vocabulary
