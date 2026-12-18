import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinate classes of points.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoordinateClassesData/article.tex --lean tests/GapCoordinateClassesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoordinateClassesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoordinateClassesData "article.tex" "fnv1a64:fdc27afd65ec8cf4" with GapCoordinateClassesData.vocabulary
