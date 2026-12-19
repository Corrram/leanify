import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The limit step of a transfinite iteration.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallObjectMkOfLimitValues/article.tex --lean tests/GapSmallObjectMkOfLimitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallObjectMkOfLimitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallObjectMkOfLimitValues "article.tex" "fnv1a64:e511ff38062fd280" with GapSmallObjectMkOfLimitValues.vocabulary
