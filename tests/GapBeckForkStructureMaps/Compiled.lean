import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Beck fork of a coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapBeckForkStructureMaps/article.tex --lean tests/GapBeckForkStructureMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBeckForkStructureMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBeckForkStructureMaps "article.tex" "fnv1a64:623caf2210bb8d4a" with GapBeckForkStructureMaps.vocabulary
