import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagrams with an adjoined vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedVertices/article.tex --lean tests/GapAdjoinedVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedVertices "article.tex" "fnv1a64:45e2b566577473ca" with GapAdjoinedVertices.vocabulary
