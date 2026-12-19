import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication of linearly disjoint subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointProducts/article.tex --lean tests/GapDisjointProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointProducts "article.tex" "fnv1a64:bc119ef0b5b90527" with GapDisjointProducts.vocabulary
