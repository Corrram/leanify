import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coinvariant tensor coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoinvariantTensorCoordinates/article.tex --lean tests/GapCoinvariantTensorCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoinvariantTensorCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoinvariantTensorCoordinates "article.tex" "fnv1a64:41f0b311d934215b" with GapCoinvariantTensorCoordinates.vocabulary
