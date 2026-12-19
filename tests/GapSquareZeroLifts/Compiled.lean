import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifts across square zero ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareZeroLifts/article.tex --lean tests/GapSquareZeroLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareZeroLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareZeroLifts "article.tex" "fnv1a64:299fb5ab1c1b5500" with GapSquareZeroLifts.vocabulary
