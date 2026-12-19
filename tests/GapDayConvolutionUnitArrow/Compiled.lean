import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical unit arrow of the given pointwise Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayConvolutionUnitArrow/article.tex --lean tests/GapDayConvolutionUnitArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayConvolutionUnitArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayConvolutionUnitArrow "article.tex" "fnv1a64:61c4944024c2313b" with GapDayConvolutionUnitArrow.vocabulary
