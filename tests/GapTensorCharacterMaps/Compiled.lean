import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Characters on tensor products.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorCharacterMaps/article.tex --lean tests/GapTensorCharacterMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorCharacterMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorCharacterMaps "article.tex" "fnv1a64:008f4a9cf4df7b12" with GapTensorCharacterMaps.vocabulary
