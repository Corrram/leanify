import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps that keep a further structure, said by an adjective of the map (stage `devices`, 2026-12): star-preserving maps, the elements of the centroid of a ring, and equivariant maps between two sets with a group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA2/article.tex --lean tests/GapDeviceVA2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA2 "article.tex" "fnv1a64:dbee473809422690" with GapDeviceVA2.vocabulary
