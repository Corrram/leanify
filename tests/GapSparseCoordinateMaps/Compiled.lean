import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Independent linear changes of coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseCoordinateMaps/article.tex --lean tests/GapSparseCoordinateMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseCoordinateMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseCoordinateMaps "article.tex" "fnv1a64:83e9be64cd97c913" with GapSparseCoordinateMaps.vocabulary
