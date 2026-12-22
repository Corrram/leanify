import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying function of a type category arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeCategoryArrowValues/article.tex --lean tests/GapTypeCategoryArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeCategoryArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeCategoryArrowValues "article.tex" "fnv1a64:954e1d33e3b9ca5e" with GapTypeCategoryArrowValues.vocabulary
