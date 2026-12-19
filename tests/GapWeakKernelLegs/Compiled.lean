import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weak kernels and equalizers.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakKernelLegs/article.tex --lean tests/GapWeakKernelLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakKernelLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakKernelLegs "article.tex" "fnv1a64:7b8787c4d4020df0" with GapWeakKernelLegs.vocabulary
