import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical maps of perfect rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapPerfectionRingMaps/article.tex --lean tests/GapPerfectionRingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPerfectionRingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPerfectionRingMaps "article.tex" "fnv1a64:bb248eba15810183" with GapPerfectionRingMaps.vocabulary
