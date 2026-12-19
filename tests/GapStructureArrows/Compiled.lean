import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition and underlying maps of structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructureArrows/article.tex --lean tests/GapStructureArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructureArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructureArrows "article.tex" "fnv1a64:b649d5ff70011bfe" with GapStructureArrows.vocabulary
