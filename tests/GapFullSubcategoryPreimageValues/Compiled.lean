import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting a morphism to a full subcategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullSubcategoryPreimageValues/article.tex --lean tests/GapFullSubcategoryPreimageValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullSubcategoryPreimageValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullSubcategoryPreimageValues "article.tex" "fnv1a64:aaa18165788bcdaf" with GapFullSubcategoryPreimageValues.vocabulary
