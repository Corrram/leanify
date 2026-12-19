import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pointwise right Kan extension property at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanPointCriterion/article.tex --lean tests/GapRightKanPointCriterion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanPointCriterion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanPointCriterion "article.tex" "fnv1a64:98e564ae2ceae1d7" with GapRightKanPointCriterion.vocabulary
