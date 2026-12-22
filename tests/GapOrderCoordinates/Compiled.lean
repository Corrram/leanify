import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical integer coordinates on locally finite groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderCoordinates/article.tex --lean tests/GapOrderCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderCoordinates "article.tex" "fnv1a64:ecff381e1f9f6be4" with GapOrderCoordinates.vocabulary
