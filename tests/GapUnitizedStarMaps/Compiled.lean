import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unitization of star endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitizedStarMaps/article.tex --lean tests/GapUnitizedStarMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitizedStarMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitizedStarMaps "article.tex" "fnv1a64:a953b3a294a3b5f5" with GapUnitizedStarMaps.vocabulary
