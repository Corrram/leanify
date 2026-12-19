import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structure morphisms and slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructureArrowSlices/article.tex --lean tests/GapStructureArrowSlices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructureArrowSlices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructureArrowSlices "article.tex" "fnv1a64:78c95547fdf72d13" with GapStructureArrowSlices.vocabulary
