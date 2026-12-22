import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates of finite products.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteChoiceCoordinates/article.tex --lean tests/GapFiniteChoiceCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteChoiceCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteChoiceCoordinates "article.tex" "fnv1a64:a8d23139116fde5e" with GapFiniteChoiceCoordinates.vocabulary
