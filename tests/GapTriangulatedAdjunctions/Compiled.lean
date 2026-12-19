import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Both adjoints of a triangulated adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangulatedAdjunctions/article.tex --lean tests/GapTriangulatedAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangulatedAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangulatedAdjunctions "article.tex" "fnv1a64:2aafe68d6e607727" with GapTriangulatedAdjunctions.vocabulary
