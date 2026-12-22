import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Middle arrows of snake sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapSnakeSequenceArrows/article.tex --lean tests/GapSnakeSequenceArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSnakeSequenceArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSnakeSequenceArrows "article.tex" "fnv1a64:8263431afc71f97f" with GapSnakeSequenceArrows.vocabulary
