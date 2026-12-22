import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shifted maps as cocycles.
Regenerate the pin with

    lake exe leanify prepare tests/GapCocycleShiftCoordinates/article.tex --lean tests/GapCocycleShiftCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCocycleShiftCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCocycleShiftCoordinates "article.tex" "fnv1a64:8a877ca8a85e5677" with GapCocycleShiftCoordinates.vocabulary
