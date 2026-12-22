import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear extensions to free categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeLinearCategoryExtensions/article.tex --lean tests/GapFreeLinearCategoryExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeLinearCategoryExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeLinearCategoryExtensions "article.tex" "fnv1a64:c8b7394320b44b2d" with GapFreeLinearCategoryExtensions.vocabulary
