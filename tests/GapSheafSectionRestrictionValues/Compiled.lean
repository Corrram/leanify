import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction in the sheaf of sections from an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafSectionRestrictionValues/article.tex --lean tests/GapSheafSectionRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafSectionRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafSectionRestrictionValues "article.tex" "fnv1a64:7a21a962f31f358d" with GapSheafSectionRestrictionValues.vocabulary
