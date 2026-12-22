import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the induced category equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedCategoryUnitValues/article.tex --lean tests/GapInducedCategoryUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedCategoryUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedCategoryUnitValues "article.tex" "fnv1a64:2b85f4fd046e32e1" with GapInducedCategoryUnitValues.vocabulary
