import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Principal ideles and archimedean coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdeleCoordinates/article.tex --lean tests/GapAdeleCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdeleCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdeleCoordinates "article.tex" "fnv1a64:79b7276dbe4cd526" with GapAdeleCoordinates.vocabulary
