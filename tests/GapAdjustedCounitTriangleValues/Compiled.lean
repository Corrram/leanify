import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjusting the counit of a bicategorical equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjustedCounitTriangleValues/article.tex --lean tests/GapAdjustedCounitTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjustedCounitTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjustedCounitTriangleValues "article.tex" "fnv1a64:38299574e5175642" with GapAdjustedCounitTriangleValues.vocabulary
