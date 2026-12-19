import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying data of the hypercover truncation comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncationHypercoverUnderlyingValues/article.tex --lean tests/GapTruncationHypercoverUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncationHypercoverUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncationHypercoverUnderlyingValues "article.tex" "fnv1a64:d67096b9c3c83939" with GapTruncationHypercoverUnderlyingValues.vocabulary
