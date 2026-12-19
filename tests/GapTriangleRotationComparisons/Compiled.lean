import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rotating triangles and shifting.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangleRotationComparisons/article.tex --lean tests/GapTriangleRotationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangleRotationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangleRotationComparisons "article.tex" "fnv1a64:aa00d5136efe631f" with GapTriangleRotationComparisons.vocabulary
