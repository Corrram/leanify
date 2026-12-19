import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bases and polynomials from coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoordinateReconstruction/article.tex --lean tests/GapCoordinateReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoordinateReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoordinateReconstruction "article.tex" "fnv1a64:fe9ddfdb4d641465" with GapCoordinateReconstruction.vocabulary
