import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Swapping summands under the equivalence of functor categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumSwapFunctorComparisons/article.tex --lean tests/GapSumSwapFunctorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumSwapFunctorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumSwapFunctorComparisons "article.tex" "fnv1a64:80f1c65318a71961" with GapSumSwapFunctorComparisons.vocabulary
