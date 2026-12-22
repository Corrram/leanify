import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Value of the lax braided point functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapBraidedPointFunctorValues/article.tex --lean tests/GapBraidedPointFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBraidedPointFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBraidedPointFunctorValues "article.tex" "fnv1a64:c92cfad35ee2e82b" with GapBraidedPointFunctorValues.vocabulary
