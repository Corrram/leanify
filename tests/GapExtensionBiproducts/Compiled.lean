import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Additivity of extension groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensionBiproducts/article.tex --lean tests/GapExtensionBiproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensionBiproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensionBiproducts "article.tex" "fnv1a64:d188146ba91db704" with GapExtensionBiproducts.vocabulary
