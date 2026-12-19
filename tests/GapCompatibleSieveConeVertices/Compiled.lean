import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertex of the cone of a compatible family.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleSieveConeVertices/article.tex --lean tests/GapCompatibleSieveConeVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleSieveConeVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleSieveConeVertices "article.tex" "fnv1a64:ebb6f03cf973c158" with GapCompatibleSieveConeVertices.vocabulary
