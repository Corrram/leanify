import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit constraint on a whiskered right lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftIdentityWhiskerValues/article.tex --lean tests/GapRightLiftIdentityWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftIdentityWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftIdentityWhiskerValues "article.tex" "fnv1a64:1a06c98dd713a93c" with GapRightLiftIdentityWhiskerValues.vocabulary
