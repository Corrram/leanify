import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rotating triangles in the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeDistinguishedTriangles/article.tex --lean tests/GapOppositeDistinguishedTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeDistinguishedTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeDistinguishedTriangles "article.tex" "fnv1a64:00a92fef2659670a" with GapOppositeDistinguishedTriangles.vocabulary
