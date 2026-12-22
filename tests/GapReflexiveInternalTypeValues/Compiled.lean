import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection law for an internal reflexive relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveInternalTypeValues/article.tex --lean tests/GapReflexiveInternalTypeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveInternalTypeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveInternalTypeValues "article.tex" "fnv1a64:67963f91c5e20b0f" with GapReflexiveInternalTypeValues.vocabulary
