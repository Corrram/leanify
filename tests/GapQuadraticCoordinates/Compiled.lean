import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinates, norms and traces in quadratic algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuadraticCoordinates/article.tex --lean tests/GapQuadraticCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuadraticCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuadraticCoordinates "article.tex" "fnv1a64:caf75b07131d3ce9" with GapQuadraticCoordinates.vocabulary
