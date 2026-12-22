import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): successor cell pushout squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapSuccessorCellPushoutSquares/article.tex --lean tests/GapSuccessorCellPushoutSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSuccessorCellPushoutSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSuccessorCellPushoutSquares "article.tex" "fnv1a64:cf26834585431b14" with GapSuccessorCellPushoutSquares.vocabulary
