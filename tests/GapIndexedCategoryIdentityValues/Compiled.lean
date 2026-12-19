import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity arrows in a disjoint union of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedCategoryIdentityValues/article.tex --lean tests/GapIndexedCategoryIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedCategoryIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedCategoryIdentityValues "article.tex" "fnv1a64:69b67db8d1562e71" with GapIndexedCategoryIdentityValues.vocabulary
