import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction induced by a universal left lift of the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftAdjunctionUnitValues/article.tex --lean tests/GapLeftLiftAdjunctionUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftAdjunctionUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftAdjunctionUnitValues "article.tex" "fnv1a64:1289c581172952ea" with GapLeftLiftAdjunctionUnitValues.vocabulary
