import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Swapping the inclusions into a sum of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumSwapInclusionComponents/article.tex --lean tests/GapSumSwapInclusionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumSwapInclusionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumSwapInclusionComponents "article.tex" "fnv1a64:5aa7013dfd3def68" with GapSumSwapInclusionComponents.vocabulary
