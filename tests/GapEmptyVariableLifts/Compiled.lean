import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial lifts over the base ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmptyVariableLifts/article.tex --lean tests/GapEmptyVariableLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmptyVariableLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmptyVariableLifts "article.tex" "fnv1a64:aa97c262f619fbc2" with GapEmptyVariableLifts.vocabulary
