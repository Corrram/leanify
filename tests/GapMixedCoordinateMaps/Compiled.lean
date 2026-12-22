import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Real coordinates of mixed embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapMixedCoordinateMaps/article.tex --lean tests/GapMixedCoordinateMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMixedCoordinateMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMixedCoordinateMaps "article.tex" "fnv1a64:847f53994afeb282" with GapMixedCoordinateMaps.vocabulary
