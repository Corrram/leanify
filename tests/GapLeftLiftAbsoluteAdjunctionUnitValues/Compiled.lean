import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction induced by an absolute left lift of the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftAbsoluteAdjunctionUnitValues/article.tex --lean tests/GapLeftLiftAbsoluteAdjunctionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftAbsoluteAdjunctionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftAbsoluteAdjunctionUnitValues "article.tex" "fnv1a64:d4317aea467f50dd" with GapLeftLiftAbsoluteAdjunctionUnitValues.vocabulary
