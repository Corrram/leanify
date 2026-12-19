import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The associator of postcomposition on shift compatible families.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftFamilyAssociatorValues/article.tex --lean tests/GapShiftFamilyAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftFamilyAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftFamilyAssociatorValues "article.tex" "fnv1a64:f26c14c8a628205b" with GapShiftFamilyAssociatorValues.vocabulary
