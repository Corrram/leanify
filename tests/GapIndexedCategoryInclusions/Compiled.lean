import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing the disjoint union of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedCategoryInclusions/article.tex --lean tests/GapIndexedCategoryInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedCategoryInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedCategoryInclusions "article.tex" "fnv1a64:659d0a2d607483b1" with GapIndexedCategoryInclusions.vocabulary
