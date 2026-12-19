import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connecting arrows at extended integer indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedTruncationBoundaries/article.tex --lean tests/GapExtendedTruncationBoundaries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedTruncationBoundaries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedTruncationBoundaries "article.tex" "fnv1a64:b2a755dafc8e8c5c" with GapExtendedTruncationBoundaries.vocabulary
