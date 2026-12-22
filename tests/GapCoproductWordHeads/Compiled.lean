import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Taking words apart at a chosen copy.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoproductWordHeads/article.tex --lean tests/GapCoproductWordHeads/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoproductWordHeads.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoproductWordHeads "article.tex" "fnv1a64:6f65f5fbd66e1d58" with GapCoproductWordHeads.vocabulary
