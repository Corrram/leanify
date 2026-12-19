import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first commuting square of a morphism of triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangleMapFirstSquare/article.tex --lean tests/GapTriangleMapFirstSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangleMapFirstSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangleMapFirstSquare "article.tex" "fnv1a64:3261e0bc443b0c38" with GapTriangleMapFirstSquare.vocabulary
