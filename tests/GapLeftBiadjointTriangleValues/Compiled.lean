import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The triangle for the chosen left adjoint in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftBiadjointTriangleValues/article.tex --lean tests/GapLeftBiadjointTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftBiadjointTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftBiadjointTriangleValues "article.tex" "fnv1a64:2980f67a49c8548a" with GapLeftBiadjointTriangleValues.vocabulary
