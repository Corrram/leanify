import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The codomain map in the first variable of a Leibniz pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutLeftArrowValues/article.tex --lean tests/GapPushoutLeftArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutLeftArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutLeftArrowValues "article.tex" "fnv1a64:3645cbb04f34fa3b" with GapPushoutLeftArrowValues.vocabulary
