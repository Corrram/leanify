import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a weak kernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakKernelTriangles/article.tex --lean tests/GapWeakKernelTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakKernelTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakKernelTriangles "article.tex" "fnv1a64:1deb8ad324c6626c" with GapWeakKernelTriangles.vocabulary
