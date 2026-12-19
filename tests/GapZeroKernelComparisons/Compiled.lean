import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels of zero differentials.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroKernelComparisons/article.tex --lean tests/GapZeroKernelComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroKernelComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroKernelComparisons "article.tex" "fnv1a64:cd3604f274564418" with GapZeroKernelComparisons.vocabulary
