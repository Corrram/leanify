import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and coproducts of constant diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantFamilyProducts/article.tex --lean tests/GapConstantFamilyProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantFamilyProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantFamilyProducts "article.tex" "fnv1a64:9711ac1525e0ed0d" with GapConstantFamilyProducts.vocabulary
