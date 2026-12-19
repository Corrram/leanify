import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Squaring the projection kernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapCentralSquareZeroKernels/article.tex --lean tests/GapCentralSquareZeroKernels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCentralSquareZeroKernels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCentralSquareZeroKernels "article.tex" "fnv1a64:fc5c1f9a0d5c64ad" with GapCentralSquareZeroKernels.vocabulary
