import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cells of the opposite bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeBicategoryCells/article.tex --lean tests/GapOppositeBicategoryCells/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeBicategoryCells.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeBicategoryCells "article.tex" "fnv1a64:81c322354f452548" with GapOppositeBicategoryCells.vocabulary
