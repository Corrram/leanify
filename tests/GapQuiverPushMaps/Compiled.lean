import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting maps through a change of vertices.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverPushMaps/article.tex --lean tests/GapQuiverPushMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverPushMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverPushMaps "article.tex" "fnv1a64:abe645122fca3fc8" with GapQuiverPushMaps.vocabulary
