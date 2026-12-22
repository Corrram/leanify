import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The triangle equations for the chosen left and right duals.
Regenerate the pin with

    lake exe leanify prepare tests/GapRigidDualTriangle/article.tex --lean tests/GapRigidDualTriangle/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRigidDualTriangle.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRigidDualTriangle "article.tex" "fnv1a64:994cb35a568f391b" with GapRigidDualTriangle.vocabulary
