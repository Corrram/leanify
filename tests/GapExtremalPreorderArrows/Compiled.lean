import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal arrows in preorders.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtremalPreorderArrows/article.tex --lean tests/GapExtremalPreorderArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtremalPreorderArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtremalPreorderArrows "article.tex" "fnv1a64:0afc054973c85ec0" with GapExtremalPreorderArrows.vocabulary
