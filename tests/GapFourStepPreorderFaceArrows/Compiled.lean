import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Moving components of face maps for a chain of four inequalities.
Regenerate the pin with

    lake exe leanify prepare tests/GapFourStepPreorderFaceArrows/article.tex --lean tests/GapFourStepPreorderFaceArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFourStepPreorderFaceArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFourStepPreorderFaceArrows "article.tex" "fnv1a64:41f691385d472425" with GapFourStepPreorderFaceArrows.vocabulary
