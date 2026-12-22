import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying functors and convolution units.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayFunctorComparison/article.tex --lean tests/GapDayFunctorComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayFunctorComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayFunctorComparison "article.tex" "fnv1a64:e4cf13e1d404f54b" with GapDayFunctorComparison.vocabulary
