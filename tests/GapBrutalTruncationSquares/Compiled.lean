import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of brutal truncation.
Regenerate the pin with

    lake exe leanify prepare tests/GapBrutalTruncationSquares/article.tex --lean tests/GapBrutalTruncationSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBrutalTruncationSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBrutalTruncationSquares "article.tex" "fnv1a64:c1cbb56c5eadac55" with GapBrutalTruncationSquares.vocabulary
