import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triangles for monadic and comonadic adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadicAdjointTriangles/article.tex --lean tests/GapMonadicAdjointTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadicAdjointTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadicAdjointTriangles "article.tex" "fnv1a64:63c0421b23d209f2" with GapMonadicAdjointTriangles.vocabulary
