import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparisons for reindexed families.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryReindexing/article.tex --lean tests/GapCategoryReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryReindexing "article.tex" "fnv1a64:b39c3989389f885b" with GapCategoryReindexing.vocabulary
