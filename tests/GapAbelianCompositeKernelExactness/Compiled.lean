import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exactness of the kernel and cokernel sequence of a composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianCompositeKernelExactness/article.tex --lean tests/GapAbelianCompositeKernelExactness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianCompositeKernelExactness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianCompositeKernelExactness "article.tex" "fnv1a64:a53f658992aacc00" with GapAbelianCompositeKernelExactness.vocabulary
