import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polar coordinate charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapMixedPolarCoordinates/article.tex --lean tests/GapMixedPolarCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMixedPolarCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMixedPolarCoordinates "article.tex" "fnv1a64:fa0769dcd5e008d4" with GapMixedPolarCoordinates.vocabulary
