import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intertwining maps out of a free representation.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeIntertwiningMaps/article.tex --lean tests/GapFreeIntertwiningMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeIntertwiningMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeIntertwiningMaps "article.tex" "fnv1a64:6eae42f9c7a3f90b" with GapFreeIntertwiningMaps.vocabulary
