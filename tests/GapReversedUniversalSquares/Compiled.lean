import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks and pushouts in opposite categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversedUniversalSquares/article.tex --lean tests/GapReversedUniversalSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversedUniversalSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversedUniversalSquares "article.tex" "fnv1a64:cf37ddaf203c7cf6" with GapReversedUniversalSquares.vocabulary
