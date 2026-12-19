import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal vertex maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalVertexArrows/article.tex --lean tests/GapUniversalVertexArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalVertexArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalVertexArrows "article.tex" "fnv1a64:df478b003c0c4648" with GapUniversalVertexArrows.vocabulary
