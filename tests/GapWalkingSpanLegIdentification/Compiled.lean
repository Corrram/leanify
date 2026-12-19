import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A functor on the walking span.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkingSpanLegIdentification/article.tex --lean tests/GapWalkingSpanLegIdentification/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkingSpanLegIdentification.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkingSpanLegIdentification "article.tex" "fnv1a64:3d64ae4cf3aa26a2" with GapWalkingSpanLegIdentification.vocabulary
