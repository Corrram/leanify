import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and tensoring in sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetTensorMaps/article.tex --lean tests/GapSetTensorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetTensorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetTensorMaps "article.tex" "fnv1a64:e7f29230c187496a" with GapSetTensorMaps.vocabulary
