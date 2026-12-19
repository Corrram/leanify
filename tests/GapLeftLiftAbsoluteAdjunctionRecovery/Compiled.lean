import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the unit from the absolute left lift of an adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftAbsoluteAdjunctionRecovery/article.tex --lean tests/GapLeftLiftAbsoluteAdjunctionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftAbsoluteAdjunctionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftAbsoluteAdjunctionRecovery "article.tex" "fnv1a64:7e0ed46d344e5bcf" with GapLeftLiftAbsoluteAdjunctionRecovery.vocabulary
