import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows of groups and rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingArrows/article.tex --lean tests/GapRingArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingArrows "article.tex" "fnv1a64:4d0c1a8d01e68e03" with GapRingArrows.vocabulary
