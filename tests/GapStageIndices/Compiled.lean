import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison maps and indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapStageIndices/article.tex --lean tests/GapStageIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStageIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStageIndices "article.tex" "fnv1a64:ab755a554e9be918" with GapStageIndices.vocabulary
