import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forgetful functor on an induced category.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedFunctorImages/article.tex --lean tests/GapInducedFunctorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedFunctorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedFunctorImages "article.tex" "fnv1a64:1b9f6f484cd92fdf" with GapInducedFunctorImages.vocabulary
