import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projections from a common refinement agree over the base.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverIntersectionProjectionMaps/article.tex --lean tests/GapHypercoverIntersectionProjectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverIntersectionProjectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverIntersectionProjectionMaps "article.tex" "fnv1a64:e2cc281de5ab1969" with GapHypercoverIntersectionProjectionMaps.vocabulary
