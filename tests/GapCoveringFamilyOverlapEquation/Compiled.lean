import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equality of the two maps from an overlap to the covered object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoveringFamilyOverlapEquation/article.tex --lean tests/GapCoveringFamilyOverlapEquation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoveringFamilyOverlapEquation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoveringFamilyOverlapEquation "article.tex" "fnv1a64:49a3357067193089" with GapCoveringFamilyOverlapEquation.vocabulary
