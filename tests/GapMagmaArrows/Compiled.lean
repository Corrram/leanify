import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows of magmas, semigroups and monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMagmaArrows/article.tex --lean tests/GapMagmaArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMagmaArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMagmaArrows "article.tex" "fnv1a64:b32ef0f3f29e0690" with GapMagmaArrows.vocabulary
