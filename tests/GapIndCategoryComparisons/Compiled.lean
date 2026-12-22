import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences of ind-categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndCategoryComparisons/article.tex --lean tests/GapIndCategoryComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndCategoryComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndCategoryComparisons "article.tex" "fnv1a64:862210f8e77079ed" with GapIndCategoryComparisons.vocabulary
