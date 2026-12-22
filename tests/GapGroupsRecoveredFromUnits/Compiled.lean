import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a group with zero from its units.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupsRecoveredFromUnits/article.tex --lean tests/GapGroupsRecoveredFromUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupsRecoveredFromUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupsRecoveredFromUnits "article.tex" "fnv1a64:ad0790991243c471" with GapGroupsRecoveredFromUnits.vocabulary
