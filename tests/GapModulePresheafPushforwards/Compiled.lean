import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying presheaves and pushforward.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePresheafPushforwards/article.tex --lean tests/GapModulePresheafPushforwards/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePresheafPushforwards.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePresheafPushforwards "article.tex" "fnv1a64:74af0188a0a69ca9" with GapModulePresheafPushforwards.vocabulary
