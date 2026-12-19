import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A triangle identity for the chosen right adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenAdjunctionTriangleValues/article.tex --lean tests/GapChosenAdjunctionTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenAdjunctionTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenAdjunctionTriangleValues "article.tex" "fnv1a64:59a53cf80254f5b0" with GapChosenAdjunctionTriangleValues.vocabulary
