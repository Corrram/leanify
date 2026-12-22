import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A family of vertex coordinates in a standard simplex and a chosen index.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplicialVertexCoordinates/article.tex --lean tests/GapSimplicialVertexCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplicialVertexCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplicialVertexCoordinates "article.tex" "fnv1a64:2f68ad3c18f2fa8d" with GapSimplicialVertexCoordinates.vocabulary
