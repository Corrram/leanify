import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of cones associated to squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareConeLegs/article.tex --lean tests/GapSquareConeLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareConeLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareConeLegs "article.tex" "fnv1a64:91de2646cb9b5a10" with GapSquareConeLegs.vocabulary
