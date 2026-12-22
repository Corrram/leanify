import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal lift of a regular adjunction unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularAdjunctionUnitLifts/article.tex --lean tests/GapRegularAdjunctionUnitLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularAdjunctionUnitLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularAdjunctionUnitLifts "article.tex" "fnv1a64:8205a45c853f0db8" with GapRegularAdjunctionUnitLifts.vocabulary
