import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of the projection of a cell attachment.
Regenerate the pin with

    lake exe leanify prepare tests/GapCellFamilyPushoutProjections/article.tex --lean tests/GapCellFamilyPushoutProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCellFamilyPushoutProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCellFamilyPushoutProjections "article.tex" "fnv1a64:742fc30fbfd70722" with GapCellFamilyPushoutProjections.vocabulary
