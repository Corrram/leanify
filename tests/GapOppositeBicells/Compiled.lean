import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two-cells in the opposite bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeBicells/article.tex --lean tests/GapOppositeBicells/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeBicells.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeBicells "article.tex" "fnv1a64:b8e90586e437e144" with GapOppositeBicells.vocabulary
