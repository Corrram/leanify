import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of octahedra.
Regenerate the pin with

    lake exe leanify prepare tests/GapOctahedralTriangleTransport/article.tex --lean tests/GapOctahedralTriangleTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOctahedralTriangleTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOctahedralTriangleTransport "article.tex" "fnv1a64:880a157a0481a36d" with GapOctahedralTriangleTransport.vocabulary
