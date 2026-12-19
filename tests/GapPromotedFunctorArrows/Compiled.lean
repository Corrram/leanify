import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Promoting a functor to a strict bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapPromotedFunctorArrows/article.tex --lean tests/GapPromotedFunctorArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPromotedFunctorArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPromotedFunctorArrows "article.tex" "fnv1a64:3cebe7cf63eaf11a" with GapPromotedFunctorArrows.vocabulary
