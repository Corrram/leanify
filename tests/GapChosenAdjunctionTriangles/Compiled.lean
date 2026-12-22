import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right triangle identity for a chosen left adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenAdjunctionTriangles/article.tex --lean tests/GapChosenAdjunctionTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenAdjunctionTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenAdjunctionTriangles "article.tex" "fnv1a64:6b09febcc481c7c2" with GapChosenAdjunctionTriangles.vocabulary
