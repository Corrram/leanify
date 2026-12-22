import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical comparison for a created equalizer is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapCreatedEqualizerComparison/article.tex --lean tests/GapCreatedEqualizerComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCreatedEqualizerComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCreatedEqualizerComparison "article.tex" "fnv1a64:7e46d26a81a86f33" with GapCreatedEqualizerComparison.vocabulary
