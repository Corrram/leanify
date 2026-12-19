import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Left homology maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftInducedHomologySquares/article.tex --lean tests/GapLeftInducedHomologySquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftInducedHomologySquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftInducedHomologySquares "article.tex" "fnv1a64:3d7752ace3444b70" with GapLeftInducedHomologySquares.vocabulary
