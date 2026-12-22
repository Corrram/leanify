import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutative squares over disjoint summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointCoproductSquares/article.tex --lean tests/GapDisjointCoproductSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointCoproductSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointCoproductSquares "article.tex" "fnv1a64:9d170fb69272348c" with GapDisjointCoproductSquares.vocabulary
