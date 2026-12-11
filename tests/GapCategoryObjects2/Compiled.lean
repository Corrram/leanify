import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Further structures of a category, chosen objects, relations of two objects, families of objects, and limits of a shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryObjects2/article.tex --lean tests/GapCategoryObjects2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryObjects2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryObjects2 "article.tex" "fnv1a64:14a822d38e3e2ccb" with GapCategoryObjects2.vocabulary
