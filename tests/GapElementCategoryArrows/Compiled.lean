import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An arrow transporting a chosen element under a functor to sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementCategoryArrows/article.tex --lean tests/GapElementCategoryArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementCategoryArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementCategoryArrows "article.tex" "fnv1a64:5588cd8c4c7d8b5a" with GapElementCategoryArrows.vocabulary
