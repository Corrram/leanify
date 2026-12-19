import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrow comparison for vertical pasting.
Regenerate the pin with

    lake exe leanify prepare tests/GapVerticalArrowPastingValues/article.tex --lean tests/GapVerticalArrowPastingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVerticalArrowPastingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVerticalArrowPastingValues "article.tex" "fnv1a64:fa120949895e2b6c" with GapVerticalArrowPastingValues.vocabulary
