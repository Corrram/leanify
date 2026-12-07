import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Further structures of a category, chosen objects, relations of two objects, families of objects, and limits of a shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryObjects4/article.tex --lean tests/GapCategoryObjects4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryObjects4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryObjects4 "article.tex" "fnv1a64:5b87b77fc78b626e" with GapCategoryObjects4.vocabulary
