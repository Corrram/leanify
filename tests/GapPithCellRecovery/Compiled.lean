import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pith factorization on cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapPithCellRecovery/article.tex --lean tests/GapPithCellRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPithCellRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPithCellRecovery "article.tex" "fnv1a64:b637feb43a4bd948" with GapPithCellRecovery.vocabulary
