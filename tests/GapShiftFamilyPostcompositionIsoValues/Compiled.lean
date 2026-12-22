import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport between isomorphic postcompositions of shifted families.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftFamilyPostcompositionIsoValues/article.tex --lean tests/GapShiftFamilyPostcompositionIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftFamilyPostcompositionIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftFamilyPostcompositionIsoValues "article.tex" "fnv1a64:8a0249bf44766233" with GapShiftFamilyPostcompositionIsoValues.vocabulary
