import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Group-like elements and the counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapHopfGroupUnitMaps/article.tex --lean tests/GapHopfGroupUnitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHopfGroupUnitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHopfGroupUnitMaps "article.tex" "fnv1a64:8fbd7060b97f665b" with GapHopfGroupUnitMaps.vocabulary
