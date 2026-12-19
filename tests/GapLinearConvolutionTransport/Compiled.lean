import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Convolution copies of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearConvolutionTransport/article.tex --lean tests/GapLinearConvolutionTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearConvolutionTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearConvolutionTransport "article.tex" "fnv1a64:323294987e277f0c" with GapLinearConvolutionTransport.vocabulary
