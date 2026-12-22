import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two paths across an assembled square.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutingSquareDiagonalValues/article.tex --lean tests/GapCommutingSquareDiagonalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutingSquareDiagonalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutingSquareDiagonalValues "article.tex" "fnv1a64:d7d911b905698499" with GapCommutingSquareDiagonalValues.vocabulary
