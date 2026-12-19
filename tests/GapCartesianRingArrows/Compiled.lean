import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of ring homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianRingArrows/article.tex --lean tests/GapCartesianRingArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianRingArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianRingArrows "article.tex" "fnv1a64:323dedcc7b61cfb0" with GapCartesianRingArrows.vocabulary
