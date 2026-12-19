import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Passing to the opposite bicategory and back recovers a two cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeCellRecovery/article.tex --lean tests/GapOppositeCellRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeCellRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeCellRecovery "article.tex" "fnv1a64:d984a409d590f778" with GapOppositeCellRecovery.vocabulary
