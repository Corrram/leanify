import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernel subobjects and finite abelian groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianGroupKernelOver/article.tex --lean tests/GapAbelianGroupKernelOver/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianGroupKernelOver.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianGroupKernelOver "article.tex" "fnv1a64:e5a3957960cea8f8" with GapAbelianGroupKernelOver.vocabulary
