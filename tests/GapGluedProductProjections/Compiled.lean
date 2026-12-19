import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projections from a glued fiber product.
Regenerate the pin with

    lake exe leanify prepare tests/GapGluedProductProjections/article.tex --lean tests/GapGluedProductProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGluedProductProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGluedProductProjections "article.tex" "fnv1a64:253b3c5778997a3b" with GapGluedProductProjections.vocabulary
