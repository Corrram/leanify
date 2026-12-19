import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered and lexicographic squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulOrderedSquares/article.tex --lean tests/GapMulOrderedSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulOrderedSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulOrderedSquares "article.tex" "fnv1a64:d4271f0557c73d64" with GapMulOrderedSquares.vocabulary
