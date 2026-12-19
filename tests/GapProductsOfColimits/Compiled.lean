import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the comparison to a product of colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductsOfColimits/article.tex --lean tests/GapProductsOfColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductsOfColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductsOfColimits "article.tex" "fnv1a64:28487ca21a599bb7" with GapProductsOfColimits.vocabulary
