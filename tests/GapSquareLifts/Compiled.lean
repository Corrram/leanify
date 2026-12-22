import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commuting squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareLifts/article.tex --lean tests/GapSquareLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareLifts "article.tex" "fnv1a64:e1713143895964ad" with GapSquareLifts.vocabulary
