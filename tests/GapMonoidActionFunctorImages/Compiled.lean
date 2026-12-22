import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action functor recovers the prescribed endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidActionFunctorImages/article.tex --lean tests/GapMonoidActionFunctorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidActionFunctorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidActionFunctorImages "article.tex" "fnv1a64:e8f7bd65695a2be3" with GapMonoidActionFunctorImages.vocabulary
