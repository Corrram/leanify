import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rectangular and square Kronecker products.
Regenerate the pin with

    lake exe leanify prepare tests/GapKroneckerProducts/article.tex --lean tests/GapKroneckerProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKroneckerProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKroneckerProducts "article.tex" "fnv1a64:8d22005412ad7e59" with GapKroneckerProducts.vocabulary
