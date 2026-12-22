import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weak kernels of distinguished triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapDistinguishedWeakKernelLifts/article.tex --lean tests/GapDistinguishedWeakKernelLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDistinguishedWeakKernelLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDistinguishedWeakKernelLifts "article.tex" "fnv1a64:aff09f5400b1ea4f" with GapDistinguishedWeakKernelLifts.vocabulary
