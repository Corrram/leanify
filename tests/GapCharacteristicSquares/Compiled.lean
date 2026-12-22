import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks and factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCharacteristicSquares/article.tex --lean tests/GapCharacteristicSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCharacteristicSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCharacteristicSquares "article.tex" "fnv1a64:ebb8b78d1203e997" with GapCharacteristicSquares.vocabulary
