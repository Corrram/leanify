import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The supremum of a family and a specified element of a complete linear order are comparable.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompleteOrderJoinComparison/article.tex --lean tests/GapCompleteOrderJoinComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompleteOrderJoinComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompleteOrderJoinComparison "article.tex" "fnv1a64:2183bbc5e28acff9" with GapCompleteOrderJoinComparison.vocabulary
