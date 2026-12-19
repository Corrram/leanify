import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection after swapping the two entries of a symmetric relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalSymmetryProjection/article.tex --lean tests/GapInternalSymmetryProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalSymmetryProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalSymmetryProjection "article.tex" "fnv1a64:9efff849856a64c3" with GapInternalSymmetryProjection.vocabulary
