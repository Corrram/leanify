import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The element functor of a diagram of neighborhoods.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberElementFunctorArrows/article.tex --lean tests/GapFiberElementFunctorArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberElementFunctorArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberElementFunctorArrows "article.tex" "fnv1a64:31510609f0b67ac1" with GapFiberElementFunctorArrows.vocabulary
