import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonals of arrow homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftArrowHomotopyDiagonals/article.tex --lean tests/GapLeftArrowHomotopyDiagonals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftArrowHomotopyDiagonals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftArrowHomotopyDiagonals "article.tex" "fnv1a64:050a0120ed0f1b58" with GapLeftArrowHomotopyDiagonals.vocabulary
