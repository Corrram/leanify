import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction induced by an absolute left extension of the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionAbsoluteAdjunctionUnitValues/article.tex --lean tests/GapLeftExtensionAbsoluteAdjunctionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionAbsoluteAdjunctionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionAbsoluteAdjunctionUnitValues "article.tex" "fnv1a64:b6aaf148f71353b5" with GapLeftExtensionAbsoluteAdjunctionUnitValues.vocabulary
