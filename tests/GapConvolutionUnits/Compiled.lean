import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit for Day convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapConvolutionUnits/article.tex --lean tests/GapConvolutionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConvolutionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConvolutionUnits "article.tex" "fnv1a64:0a89e71359f9133a" with GapConvolutionUnits.vocabulary
