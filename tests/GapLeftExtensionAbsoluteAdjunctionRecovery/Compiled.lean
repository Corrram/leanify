import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the unit from the absolute left extension of an adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionAbsoluteAdjunctionRecovery/article.tex --lean tests/GapLeftExtensionAbsoluteAdjunctionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionAbsoluteAdjunctionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionAbsoluteAdjunctionRecovery "article.tex" "fnv1a64:27aec3fd858477f5" with GapLeftExtensionAbsoluteAdjunctionRecovery.vocabulary
