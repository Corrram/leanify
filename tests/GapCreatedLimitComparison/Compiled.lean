import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison for a created limit is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapCreatedLimitComparison/article.tex --lean tests/GapCreatedLimitComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCreatedLimitComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCreatedLimitComparison "article.tex" "fnv1a64:ebb8e75b622fc43f" with GapCreatedLimitComparison.vocabulary
