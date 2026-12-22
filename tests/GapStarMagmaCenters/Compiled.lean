import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Centers of star magmas.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarMagmaCenters/article.tex --lean tests/GapStarMagmaCenters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarMagmaCenters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarMagmaCenters "article.tex" "fnv1a64:d2b63375eab08906" with GapStarMagmaCenters.vocabulary
