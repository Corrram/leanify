import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of a morphism between shifted families.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftFamilyPostcompositionValues/article.tex --lean tests/GapShiftFamilyPostcompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftFamilyPostcompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftFamilyPostcompositionValues "article.tex" "fnv1a64:75e5b69cf2d79178" with GapShiftFamilyPostcompositionValues.vocabulary
