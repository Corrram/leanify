import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison for a created colimit is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapCreatedColimitComparison/article.tex --lean tests/GapCreatedColimitComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCreatedColimitComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCreatedColimitComparison "article.tex" "fnv1a64:20f179912b40d909" with GapCreatedColimitComparison.vocabulary
