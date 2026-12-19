import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subgroups and quotient groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianGroupKernelComparisons/article.tex --lean tests/GapAbelianGroupKernelComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianGroupKernelComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianGroupKernelComparisons "article.tex" "fnv1a64:e56631f62d12f21d" with GapAbelianGroupKernelComparisons.vocabulary
