import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changes of source in ring hom spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopologicalRingTransportMaps/article.tex --lean tests/GapTopologicalRingTransportMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopologicalRingTransportMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopologicalRingTransportMaps "article.tex" "fnv1a64:b6ecaf5d635705e4" with GapTopologicalRingTransportMaps.vocabulary
