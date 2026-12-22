import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of opposite squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeSquareComponents/article.tex --lean tests/GapOppositeSquareComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeSquareComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeSquareComponents "article.tex" "fnv1a64:0af63c4beac3b06b" with GapOppositeSquareComponents.vocabulary
