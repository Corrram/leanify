import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction on thin skeletons.
Regenerate the pin with

    lake exe leanify prepare tests/GapThinSkeletonAdjointValues/article.tex --lean tests/GapThinSkeletonAdjointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThinSkeletonAdjointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThinSkeletonAdjointValues "article.tex" "fnv1a64:001a0f3dbc68dc10" with GapThinSkeletonAdjointValues.vocabulary
