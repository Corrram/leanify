import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triangles for adjunctions induced by base change.
Regenerate the pin with

    lake exe leanify prepare tests/GapBaseChangeAdjunctionTriangles/article.tex --lean tests/GapBaseChangeAdjunctionTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBaseChangeAdjunctionTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBaseChangeAdjunctionTriangles "article.tex" "fnv1a64:f443ac444d0130c5" with GapBaseChangeAdjunctionTriangles.vocabulary
