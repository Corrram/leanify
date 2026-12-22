import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates of nonsingular points.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonsingularPointCoordinates/article.tex --lean tests/GapNonsingularPointCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonsingularPointCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonsingularPointCoordinates "article.tex" "fnv1a64:945f807a68a0265c" with GapNonsingularPointCoordinates.vocabulary
