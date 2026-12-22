import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right triangle identity evaluated at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionTriangleComponent/article.tex --lean tests/GapAdjunctionTriangleComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionTriangleComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionTriangleComponent "article.tex" "fnv1a64:7f79b2217b23fc15" with GapAdjunctionTriangleComponent.vocabulary
