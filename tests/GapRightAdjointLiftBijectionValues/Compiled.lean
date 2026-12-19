import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal fillers in the right adjoint square.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightAdjointLiftBijectionValues/article.tex --lean tests/GapRightAdjointLiftBijectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightAdjointLiftBijectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightAdjointLiftBijectionValues "article.tex" "fnv1a64:28040d7e5cf21eb9" with GapRightAdjointLiftBijectionValues.vocabulary
