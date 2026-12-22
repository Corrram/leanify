import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indexed partitions and equidecompositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedPiecesData/article.tex --lean tests/GapIndexedPiecesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedPiecesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedPiecesData "article.tex" "fnv1a64:392db92e1cb74664" with GapIndexedPiecesData.vocabulary
