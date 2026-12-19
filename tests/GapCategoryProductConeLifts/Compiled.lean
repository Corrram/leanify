import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of small categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryProductConeLifts/article.tex --lean tests/GapCategoryProductConeLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryProductConeLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryProductConeLifts "article.tex" "fnv1a64:ded9796614c68a9b" with GapCategoryProductConeLifts.vocabulary
