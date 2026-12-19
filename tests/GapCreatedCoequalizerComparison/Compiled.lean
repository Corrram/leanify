import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison for a created coequalizer is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapCreatedCoequalizerComparison/article.tex --lean tests/GapCreatedCoequalizerComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCreatedCoequalizerComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCreatedCoequalizerComparison "article.tex" "fnv1a64:c3de0f0998256235" with GapCreatedCoequalizerComparison.vocabulary
