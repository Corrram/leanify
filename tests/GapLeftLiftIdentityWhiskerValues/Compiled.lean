import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit constraint on a whiskered left lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftIdentityWhiskerValues/article.tex --lean tests/GapLeftLiftIdentityWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftIdentityWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftIdentityWhiskerValues "article.tex" "fnv1a64:e4a8c0b50841fcb7" with GapLeftLiftIdentityWhiskerValues.vocabulary
