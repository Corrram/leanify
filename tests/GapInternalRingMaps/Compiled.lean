import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between internal objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalRingMaps/article.tex --lean tests/GapInternalRingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalRingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalRingMaps "article.tex" "fnv1a64:452fec4cb0aabf3b" with GapInternalRingMaps.vocabulary
