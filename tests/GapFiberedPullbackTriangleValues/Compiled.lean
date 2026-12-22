import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of successive Cartesian lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberedPullbackTriangleValues/article.tex --lean tests/GapFiberedPullbackTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberedPullbackTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberedPullbackTriangleValues "article.tex" "fnv1a64:23d0ea8896d197b9" with GapFiberedPullbackTriangleValues.vocabulary
