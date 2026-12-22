import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Collecting the overlap indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverTotalIndices/article.tex --lean tests/GapHypercoverTotalIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverTotalIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverTotalIndices "article.tex" "fnv1a64:05d635c210c1ed6d" with GapHypercoverTotalIndices.vocabulary
