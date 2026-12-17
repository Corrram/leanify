import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects in equivalent models.
Regenerate the pin with

    lake exe leanify prepare tests/GapNumberedCategories/article.tex --lean tests/GapNumberedCategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNumberedCategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNumberedCategories "article.tex" "fnv1a64:dd108384157920a7" with GapNumberedCategories.vocabulary
