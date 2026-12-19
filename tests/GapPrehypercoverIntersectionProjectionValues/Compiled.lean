import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degree zero projections from an intersection of prehypercovers.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrehypercoverIntersectionProjectionValues/article.tex --lean tests/GapPrehypercoverIntersectionProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrehypercoverIntersectionProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrehypercoverIntersectionProjectionValues "article.tex" "fnv1a64:61cb1be1df9ac0d4" with GapPrehypercoverIntersectionProjectionValues.vocabulary
