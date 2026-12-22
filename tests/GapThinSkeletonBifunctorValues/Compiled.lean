import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a bifunctor on thin skeletons.
Regenerate the pin with

    lake exe leanify prepare tests/GapThinSkeletonBifunctorValues/article.tex --lean tests/GapThinSkeletonBifunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThinSkeletonBifunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThinSkeletonBifunctorValues "article.tex" "fnv1a64:9d1ef04778b259eb" with GapThinSkeletonBifunctorValues.vocabulary
