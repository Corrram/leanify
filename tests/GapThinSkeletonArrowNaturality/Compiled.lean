import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality on thin skeletons.
Regenerate the pin with

    lake exe leanify prepare tests/GapThinSkeletonArrowNaturality/article.tex --lean tests/GapThinSkeletonArrowNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThinSkeletonArrowNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThinSkeletonArrowNaturality "article.tex" "fnv1a64:43228b83cd6d35c4" with GapThinSkeletonArrowNaturality.vocabulary
