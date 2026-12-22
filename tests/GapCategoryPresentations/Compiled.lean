import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows in presented categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryPresentations/article.tex --lean tests/GapCategoryPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryPresentations "article.tex" "fnv1a64:cb334aaac0f8f65d" with GapCategoryPresentations.vocabulary
