import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a Grothendieck construction in the slice of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckOverCategoryValues/article.tex --lean tests/GapGrothendieckOverCategoryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckOverCategoryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckOverCategoryValues "article.tex" "fnv1a64:dc4b5d9901483574" with GapGrothendieckOverCategoryValues.vocabulary
