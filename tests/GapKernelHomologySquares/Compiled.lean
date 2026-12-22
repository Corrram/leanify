import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology via the kernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelHomologySquares/article.tex --lean tests/GapKernelHomologySquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelHomologySquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelHomologySquares "article.tex" "fnv1a64:728a58c118fe505d" with GapKernelHomologySquares.vocabulary
