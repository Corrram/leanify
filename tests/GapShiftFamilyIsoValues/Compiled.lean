import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Assembling isomorphisms between shift compatible families.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftFamilyIsoValues/article.tex --lean tests/GapShiftFamilyIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftFamilyIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftFamilyIsoValues "article.tex" "fnv1a64:d45c89b560c61118" with GapShiftFamilyIsoValues.vocabulary
