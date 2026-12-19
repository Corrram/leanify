import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit and tensor comparisons for Day convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayConvolutionComparisons/article.tex --lean tests/GapDayConvolutionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayConvolutionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayConvolutionComparisons "article.tex" "fnv1a64:36a53ccfecfa1b33" with GapDayConvolutionComparisons.vocabulary
