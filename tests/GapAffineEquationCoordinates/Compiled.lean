import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates on an elliptic Weierstrass curve.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineEquationCoordinates/article.tex --lean tests/GapAffineEquationCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineEquationCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineEquationCoordinates "article.tex" "fnv1a64:ff36fb86e4ad73c6" with GapAffineEquationCoordinates.vocabulary
