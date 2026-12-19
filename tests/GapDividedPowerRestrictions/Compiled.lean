import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction to divided power subideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapDividedPowerRestrictions/article.tex --lean tests/GapDividedPowerRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDividedPowerRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDividedPowerRestrictions "article.tex" "fnv1a64:aa6586853439618f" with GapDividedPowerRestrictions.vocabulary
