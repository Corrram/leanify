import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Head sums for singleton vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapVectorHeadSums/article.tex --lean tests/GapVectorHeadSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVectorHeadSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVectorHeadSums "article.tex" "fnv1a64:e809bf2b2bd147e5" with GapVectorHeadSums.vocabulary
