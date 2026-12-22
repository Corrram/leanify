import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction induced by a universal left extension of the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionAdjunctionUnitValues/article.tex --lean tests/GapLeftExtensionAdjunctionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionAdjunctionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionAdjunctionUnitValues "article.tex" "fnv1a64:a3ca47a8508d0bf0" with GapLeftExtensionAdjunctionUnitValues.vocabulary
