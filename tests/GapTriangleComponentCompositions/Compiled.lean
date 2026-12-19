import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Componentwise composition of triangle morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangleComponentCompositions/article.tex --lean tests/GapTriangleComponentCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangleComponentCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangleComponentCompositions "article.tex" "fnv1a64:b8f289a6355e3d28" with GapTriangleComponentCompositions.vocabulary
