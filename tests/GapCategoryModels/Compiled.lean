import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects under changes of universe.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryModels/article.tex --lean tests/GapCategoryModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryModels "article.tex" "fnv1a64:e22d7cda25bde402" with GapCategoryModels.vocabulary
