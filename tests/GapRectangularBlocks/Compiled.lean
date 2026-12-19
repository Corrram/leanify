import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splitting and assembling a block matrix.
Regenerate the pin with

    lake exe leanify prepare tests/GapRectangularBlocks/article.tex --lean tests/GapRectangularBlocks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRectangularBlocks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRectangularBlocks "article.tex" "fnv1a64:5ac5cdf45cdda7e8" with GapRectangularBlocks.vocabulary
