import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coherence maps of Day convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayConvolutionCoherence/article.tex --lean tests/GapDayConvolutionCoherence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayConvolutionCoherence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayConvolutionCoherence "article.tex" "fnv1a64:d33d57b874c42834" with GapDayConvolutionCoherence.vocabulary
