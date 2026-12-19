import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushout pasting laws.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutCoconePastingLaws/article.tex --lean tests/GapPushoutCoconePastingLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutCoconePastingLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutCoconePastingLaws "article.tex" "fnv1a64:be9cec0bddde6545" with GapPushoutCoconePastingLaws.vocabulary
