import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Blocks and cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapBlockAndCellPresentations/article.tex --lean tests/GapBlockAndCellPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBlockAndCellPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBlockAndCellPresentations "article.tex" "fnv1a64:3ccb284ef12b01b7" with GapBlockAndCellPresentations.vocabulary
