import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the convolution determined by the chosen Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayConvolutionValue/article.tex --lean tests/GapDayConvolutionValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayConvolutionValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayConvolutionValue "article.tex" "fnv1a64:2d11dbb39077df5e" with GapDayConvolutionValue.vocabulary
