import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the thin skeleton equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapThinSkeletonUnitComponents/article.tex --lean tests/GapThinSkeletonUnitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThinSkeletonUnitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThinSkeletonUnitComponents "article.tex" "fnv1a64:26f3afb23820ca17" with GapThinSkeletonUnitComponents.vocabulary
