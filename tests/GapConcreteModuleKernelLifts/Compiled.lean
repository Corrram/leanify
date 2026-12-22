import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels and cokernels of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteModuleKernelLifts/article.tex --lean tests/GapConcreteModuleKernelLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteModuleKernelLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteModuleKernelLifts "article.tex" "fnv1a64:788377ba1c2eb6dc" with GapConcreteModuleKernelLifts.vocabulary
