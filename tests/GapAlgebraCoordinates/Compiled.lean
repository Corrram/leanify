import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates and indexed families.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraCoordinates/article.tex --lean tests/GapAlgebraCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraCoordinates "article.tex" "fnv1a64:9fef14f7d908d5df" with GapAlgebraCoordinates.vocabulary
