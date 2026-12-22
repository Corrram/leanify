import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two readings of a commutative square.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleArrowSquares/article.tex --lean tests/GapDoubleArrowSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleArrowSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleArrowSquares "article.tex" "fnv1a64:f2071a334b8eae66" with GapDoubleArrowSquares.vocabulary
