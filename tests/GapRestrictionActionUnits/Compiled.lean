import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity restriction of an action.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictionActionUnits/article.tex --lean tests/GapRestrictionActionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictionActionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictionActionUnits "article.tex" "fnv1a64:6be4856813ce658f" with GapRestrictionActionUnits.vocabulary
