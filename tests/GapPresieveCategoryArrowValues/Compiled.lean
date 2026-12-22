import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure map of a presieve object.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveCategoryArrowValues/article.tex --lean tests/GapPresieveCategoryArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveCategoryArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveCategoryArrowValues "article.tex" "fnv1a64:d1a232f69cc97f01" with GapPresieveCategoryArrowValues.vocabulary
