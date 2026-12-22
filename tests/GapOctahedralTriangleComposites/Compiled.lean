import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successive comparison maps in the octahedron.
Regenerate the pin with

    lake exe leanify prepare tests/GapOctahedralTriangleComposites/article.tex --lean tests/GapOctahedralTriangleComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOctahedralTriangleComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOctahedralTriangleComposites "article.tex" "fnv1a64:47365583980087cc" with GapOctahedralTriangleComposites.vocabulary
