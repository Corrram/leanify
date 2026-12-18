import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recurrences with a prescribed past.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegerHistoryData/article.tex --lean tests/GapIntegerHistoryData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegerHistoryData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegerHistoryData "article.tex" "fnv1a64:d3e8298cce70328d" with GapIntegerHistoryData.vocabulary
