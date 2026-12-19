import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction for restricted coslice pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedPushoutAdjunctionValues/article.tex --lean tests/GapRestrictedPushoutAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedPushoutAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedPushoutAdjunctionValues "article.tex" "fnv1a64:fb459d4bd0a41ed6" with GapRestrictedPushoutAdjunctionValues.vocabulary
