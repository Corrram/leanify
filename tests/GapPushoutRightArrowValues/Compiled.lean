import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The codomain of a Leibniz pushout square.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutRightArrowValues/article.tex --lean tests/GapPushoutRightArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutRightArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutRightArrowValues "article.tex" "fnv1a64:1d7addfc2f92106b" with GapPushoutRightArrowValues.vocabulary
