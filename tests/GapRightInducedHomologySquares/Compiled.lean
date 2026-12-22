import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Right homology maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightInducedHomologySquares/article.tex --lean tests/GapRightInducedHomologySquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightInducedHomologySquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightInducedHomologySquares "article.tex" "fnv1a64:6583aa2dd5736ad4" with GapRightInducedHomologySquares.vocabulary
