import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of tensor maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafTensorSquares/article.tex --lean tests/GapPresheafTensorSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafTensorSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafTensorSquares "article.tex" "fnv1a64:e0e4a8a681beff37" with GapPresheafTensorSquares.vocabulary
