import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition on slices and coslices.
Regenerate the pin with

    lake exe leanify prepare tests/GapPostcompositionOnSlices/article.tex --lean tests/GapPostcompositionOnSlices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPostcompositionOnSlices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPostcompositionOnSlices "article.tex" "fnv1a64:188dc9869d8ee6bb" with GapPostcompositionOnSlices.vocabulary
