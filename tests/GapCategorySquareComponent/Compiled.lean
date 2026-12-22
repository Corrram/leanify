import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward comparison at an object of a commutative square of endofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategorySquareComponent/article.tex --lean tests/GapCategorySquareComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategorySquareComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategorySquareComponent "article.tex" "fnv1a64:747b6319f11288b2" with GapCategorySquareComponent.vocabulary
