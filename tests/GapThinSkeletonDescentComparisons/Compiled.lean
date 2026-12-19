import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the thin skeleton descent comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapThinSkeletonDescentComparisons/article.tex --lean tests/GapThinSkeletonDescentComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThinSkeletonDescentComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThinSkeletonDescentComparisons "article.tex" "fnv1a64:0576f4791398280a" with GapThinSkeletonDescentComparisons.vocabulary
