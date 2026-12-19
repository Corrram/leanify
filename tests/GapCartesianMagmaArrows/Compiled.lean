import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of magma homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianMagmaArrows/article.tex --lean tests/GapCartesianMagmaArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianMagmaArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianMagmaArrows "article.tex" "fnv1a64:40883f87b90ccf79" with GapCartesianMagmaArrows.vocabulary
