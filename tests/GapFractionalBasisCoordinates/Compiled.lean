import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bases of fractional ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionalBasisCoordinates/article.tex --lean tests/GapFractionalBasisCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionalBasisCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionalBasisCoordinates "article.tex" "fnv1a64:e1f5388973d15fc7" with GapFractionalBasisCoordinates.vocabulary
