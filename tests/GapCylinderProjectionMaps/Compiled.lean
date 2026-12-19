import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a cylinder of complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapCylinderProjectionMaps/article.tex --lean tests/GapCylinderProjectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCylinderProjectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCylinderProjectionMaps "article.tex" "fnv1a64:881213b180029e93" with GapCylinderProjectionMaps.vocabulary
