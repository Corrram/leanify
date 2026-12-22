import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing three adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeAdjointQuadruples/article.tex --lean tests/GapOppositeAdjointQuadruples/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeAdjointQuadruples.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeAdjointQuadruples "article.tex" "fnv1a64:6f02cb583cb86b15" with GapOppositeAdjointQuadruples.vocabulary
