import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Applying a functor via its Yoneda map.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaFunctorArrowImages/article.tex --lean tests/GapYonedaFunctorArrowImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaFunctorArrowImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaFunctorArrowImages "article.tex" "fnv1a64:3398d0a9317b6846" with GapYonedaFunctorArrowImages.vocabulary
