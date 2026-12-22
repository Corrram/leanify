import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cylinder structure map of a pair of refinements.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverCylinderComponents/article.tex --lean tests/GapCoverCylinderComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverCylinderComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverCylinderComponents "article.tex" "fnv1a64:5f50d4638b6a5a63" with GapCoverCylinderComponents.vocabulary
