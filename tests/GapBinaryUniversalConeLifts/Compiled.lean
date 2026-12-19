import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Biproducts from products and coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryUniversalConeLifts/article.tex --lean tests/GapBinaryUniversalConeLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryUniversalConeLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryUniversalConeLifts "article.tex" "fnv1a64:7d18aec8c5f56d81" with GapBinaryUniversalConeLifts.vocabulary
