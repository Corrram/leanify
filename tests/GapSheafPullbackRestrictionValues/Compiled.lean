import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The restriction of a sheaf along the pullback of a slice object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafPullbackRestrictionValues/article.tex --lean tests/GapSheafPullbackRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafPullbackRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafPullbackRestrictionValues "article.tex" "fnv1a64:b0139c9230366d02" with GapSheafPullbackRestrictionValues.vocabulary
