import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Moving components of face maps for a chain of three inequalities.
Regenerate the pin with

    lake exe leanify prepare tests/GapThreeStepPreorderFaceArrows/article.tex --lean tests/GapThreeStepPreorderFaceArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThreeStepPreorderFaceArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThreeStepPreorderFaceArrows "article.tex" "fnv1a64:725a3da6e20c8c0b" with GapThreeStepPreorderFaceArrows.vocabulary
