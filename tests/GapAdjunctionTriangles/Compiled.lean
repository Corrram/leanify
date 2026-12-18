import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units, counits and triangle identities.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionTriangles/article.tex --lean tests/GapAdjunctionTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionTriangles "article.tex" "fnv1a64:7690882a80ba96cf" with GapAdjunctionTriangles.vocabulary
