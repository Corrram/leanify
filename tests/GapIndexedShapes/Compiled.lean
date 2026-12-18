import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms of diagram shapes and closure of object sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedShapes/article.tex --lean tests/GapIndexedShapes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedShapes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedShapes "article.tex" "fnv1a64:0b363307acf2d46b" with GapIndexedShapes.vocabulary
