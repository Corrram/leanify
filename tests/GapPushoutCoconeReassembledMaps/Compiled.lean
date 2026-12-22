import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reassembling a mapped pushout cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutCoconeReassembledMaps/article.tex --lean tests/GapPushoutCoconeReassembledMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutCoconeReassembledMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutCoconeReassembledMaps "article.tex" "fnv1a64:90c070ab4c3ce426" with GapPushoutCoconeReassembledMaps.vocabulary
