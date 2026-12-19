import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology via the cokernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokernelHomologySquares/article.tex --lean tests/GapCokernelHomologySquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokernelHomologySquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokernelHomologySquares "article.tex" "fnv1a64:e0515198bc43ab55" with GapCokernelHomologySquares.vocabulary
