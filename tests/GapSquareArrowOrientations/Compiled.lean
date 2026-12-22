import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two orientations of a square as an arrow of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareArrowOrientations/article.tex --lean tests/GapSquareArrowOrientations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareArrowOrientations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareArrowOrientations "article.tex" "fnv1a64:968ec41f71c8334a" with GapSquareArrowOrientations.vocabulary
