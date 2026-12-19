import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of finite biproduct maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductMatrices/article.tex --lean tests/GapBiproductMatrices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductMatrices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductMatrices "article.tex" "fnv1a64:0e980b87f8c5e5e6" with GapBiproductMatrices.vocabulary
