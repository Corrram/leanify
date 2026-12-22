import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Duality in the snake diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSnakeOppositeComparisons/article.tex --lean tests/GapSnakeOppositeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSnakeOppositeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSnakeOppositeComparisons "article.tex" "fnv1a64:b475808b0dbcbf34" with GapSnakeOppositeComparisons.vocabulary
