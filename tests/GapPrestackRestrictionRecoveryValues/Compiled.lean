import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for restriction of a presheaf of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrestackRestrictionRecoveryValues/article.tex --lean tests/GapPrestackRestrictionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrestackRestrictionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrestackRestrictionRecoveryValues "article.tex" "fnv1a64:8324e398b5028089" with GapPrestackRestrictionRecoveryValues.vocabulary
