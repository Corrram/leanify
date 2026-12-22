import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splitting a tensor index.
Regenerate the pin with

    lake exe leanify prepare tests/GapHolorCoordinates/article.tex --lean tests/GapHolorCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHolorCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHolorCoordinates "article.tex" "fnv1a64:f2f58b42c350966d" with GapHolorCoordinates.vocabulary
