import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates in the two tropical conventions.
Regenerate the pin with

    lake exe leanify prepare tests/GapTropicalDualCoordinates/article.tex --lean tests/GapTropicalDualCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTropicalDualCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTropicalDualCoordinates "article.tex" "fnv1a64:1d3371e35e4f3f5c" with GapTropicalDualCoordinates.vocabulary
