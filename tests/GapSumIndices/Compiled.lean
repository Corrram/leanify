import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Separating and reindexing summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumIndices/article.tex --lean tests/GapSumIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumIndices "article.tex" "fnv1a64:ac478a7aa7e5d684" with GapSumIndices.vocabulary
