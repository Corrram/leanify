import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying cell of a lifted two-cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedBicategoryCellValues/article.tex --lean tests/GapInducedBicategoryCellValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedBicategoryCellValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedBicategoryCellValues "article.tex" "fnv1a64:959a8c7878e2a0ed" with GapInducedBicategoryCellValues.vocabulary
