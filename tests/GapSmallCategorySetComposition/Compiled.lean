import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit equation for a category encoded by sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallCategorySetComposition/article.tex --lean tests/GapSmallCategorySetComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallCategorySetComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallCategorySetComposition "article.tex" "fnv1a64:38480e85d13f847b" with GapSmallCategorySetComposition.vocabulary
