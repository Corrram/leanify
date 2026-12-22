import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Hamming weight and significant bits.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryWeightData/article.tex --lean tests/GapBinaryWeightData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryWeightData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryWeightData "article.tex" "fnv1a64:6f33821434231974" with GapBinaryWeightData.vocabulary
