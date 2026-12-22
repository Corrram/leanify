import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings of a simple algebraic extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedElementMaps/article.tex --lean tests/GapAdjoinedElementMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedElementMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedElementMaps "article.tex" "fnv1a64:217669c649fca625" with GapAdjoinedElementMaps.vocabulary
