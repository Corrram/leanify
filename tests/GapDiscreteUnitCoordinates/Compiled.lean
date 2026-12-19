import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates for locally finite units.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteUnitCoordinates/article.tex --lean tests/GapDiscreteUnitCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteUnitCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteUnitCoordinates "article.tex" "fnv1a64:998f64279cf6fa63" with GapDiscreteUnitCoordinates.vocabulary
