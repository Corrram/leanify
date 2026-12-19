import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The triangle for the chosen right adjoint in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightBiadjointTriangleValues/article.tex --lean tests/GapRightBiadjointTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightBiadjointTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightBiadjointTriangleValues "article.tex" "fnv1a64:caabba850df4403f" with GapRightBiadjointTriangleValues.vocabulary
