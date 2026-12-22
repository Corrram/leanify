import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The triangle identity for the adjunction assembled from its unit and counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionFromTriangles/article.tex --lean tests/GapAdjunctionFromTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionFromTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionFromTriangles "article.tex" "fnv1a64:89a1df80ec07cd03" with GapAdjunctionFromTriangles.vocabulary
