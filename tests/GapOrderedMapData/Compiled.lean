import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order and involution on bundled homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedMapData/article.tex --lean tests/GapOrderedMapData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedMapData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedMapData "article.tex" "fnv1a64:dc979848b7c0e7d1" with GapOrderedMapData.vocabulary
