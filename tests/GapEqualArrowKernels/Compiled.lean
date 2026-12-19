import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identifying kernels and cokernels of equal maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapEqualArrowKernels/article.tex --lean tests/GapEqualArrowKernels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEqualArrowKernels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEqualArrowKernels "article.tex" "fnv1a64:e1da3c0abee029a8" with GapEqualArrowKernels.vocabulary
