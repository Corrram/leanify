import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an action groupoid functor on the arrow determined by its target and scalar.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupoidActionUncurryingValues/article.tex --lean tests/GapGroupoidActionUncurryingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupoidActionUncurryingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupoidActionUncurryingValues "article.tex" "fnv1a64:0950f281bd63ead8" with GapGroupoidActionUncurryingValues.vocabulary
