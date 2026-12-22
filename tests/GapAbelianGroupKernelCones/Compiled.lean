import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels and cokernels of abelian groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianGroupKernelCones/article.tex --lean tests/GapAbelianGroupKernelCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianGroupKernelCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianGroupKernelCones "article.tex" "fnv1a64:855e1c7d99c7e21a" with GapAbelianGroupKernelCones.vocabulary
