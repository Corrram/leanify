import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates from algebraically independent families.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraicallyIndependentCoordinates/article.tex --lean tests/GapAlgebraicallyIndependentCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraicallyIndependentCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraicallyIndependentCoordinates "article.tex" "fnv1a64:22998fbad302502d" with GapAlgebraicallyIndependentCoordinates.vocabulary
