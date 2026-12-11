import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pretriangulated and triangulated categories, concrete categories, commutative monoid objects, actions and duals, limits of a shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryClasses62/article.tex --lean tests/GapCategoryClasses62/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryClasses62.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryClasses62 "article.tex" "fnv1a64:35d0c4e0cb3ee9c6" with GapCategoryClasses62.vocabulary
