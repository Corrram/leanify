import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fibers of Grothendieck constructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedCategories/article.tex --lean tests/GapIndexedCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedCategories "article.tex" "fnv1a64:33e171b104fc05d9" with GapIndexedCategories.vocabulary
