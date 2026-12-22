import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying two cell of the induced bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedCellRecovery/article.tex --lean tests/GapInducedCellRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedCellRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedCellRecovery "article.tex" "fnv1a64:5c2ea05dafb29fcf" with GapInducedCellRecovery.vocabulary
