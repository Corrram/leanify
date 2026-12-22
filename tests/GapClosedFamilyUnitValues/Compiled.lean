import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of a family of closed monoidal categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedFamilyUnitValues/article.tex --lean tests/GapClosedFamilyUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedFamilyUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedFamilyUnitValues "article.tex" "fnv1a64:f770100c51928b65" with GapClosedFamilyUnitValues.vocabulary
