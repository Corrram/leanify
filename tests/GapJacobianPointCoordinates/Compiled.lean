import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Jacobian representatives of curve points.
Regenerate the pin with

    lake exe leanify prepare tests/GapJacobianPointCoordinates/article.tex --lean tests/GapJacobianPointCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJacobianPointCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJacobianPointCoordinates "article.tex" "fnv1a64:0848b291fa935ad3" with GapJacobianPointCoordinates.vocabulary
