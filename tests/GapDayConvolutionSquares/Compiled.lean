import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit square of Day convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayConvolutionSquares/article.tex --lean tests/GapDayConvolutionSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayConvolutionSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayConvolutionSquares "article.tex" "fnv1a64:df07016e11473ea4" with GapDayConvolutionSquares.vocabulary
