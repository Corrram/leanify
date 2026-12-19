import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interchange for joins.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinInterchangeSquares/article.tex --lean tests/GapJoinInterchangeSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinInterchangeSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinInterchangeSquares "article.tex" "fnv1a64:56fae6f8f8643a81" with GapJoinInterchangeSquares.vocabulary
