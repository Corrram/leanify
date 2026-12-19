import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an arrow under the one object bicategory construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalEndArrowValues/article.tex --lean tests/GapMonoidalEndArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalEndArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalEndArrowValues "article.tex" "fnv1a64:116728b82971ee39" with GapMonoidalEndArrowValues.vocabulary
