import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedBiproducts/article.tex --lean tests/GapRestrictedBiproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedBiproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedBiproducts "article.tex" "fnv1a64:9910e7b0613af9ca" with GapRestrictedBiproducts.vocabulary
