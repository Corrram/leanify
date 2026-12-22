import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shifting and rotating mapping cones.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeTriangleShifts/article.tex --lean tests/GapConeTriangleShifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeTriangleShifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeTriangleShifts "article.tex" "fnv1a64:5591b27a49c8935a" with GapConeTriangleShifts.vocabulary
