import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduced fractions and orders of vanishing.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionCoordinates/article.tex --lean tests/GapFractionCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionCoordinates "article.tex" "fnv1a64:3f7c1cfdb8d3afe3" with GapFractionCoordinates.vocabulary
