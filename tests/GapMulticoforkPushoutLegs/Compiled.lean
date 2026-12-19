import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushouts as multicoforks.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulticoforkPushoutLegs/article.tex --lean tests/GapMulticoforkPushoutLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulticoforkPushoutLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulticoforkPushoutLegs "article.tex" "fnv1a64:cfb5a806d20f5a12" with GapMulticoforkPushoutLegs.vocabulary
