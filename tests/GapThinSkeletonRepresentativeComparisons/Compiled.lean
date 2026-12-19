import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the thin skeleton representative comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapThinSkeletonRepresentativeComparisons/article.tex --lean tests/GapThinSkeletonRepresentativeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThinSkeletonRepresentativeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThinSkeletonRepresentativeComparisons "article.tex" "fnv1a64:ab1900e1629d9137" with GapThinSkeletonRepresentativeComparisons.vocabulary
