import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects built from objects and properties of objects of a category, and further structures and properties of a category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryObjects/article.tex --lean tests/GapCategoryObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryObjects "article.tex" "fnv1a64:3b3f41792d695cd2" with GapCategoryObjects.vocabulary
