import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of evaluation after transport along equal indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductCategoryTransportNaturality/article.tex --lean tests/GapProductCategoryTransportNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductCategoryTransportNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductCategoryTransportNaturality "article.tex" "fnv1a64:36cd7967dc199868" with GapProductCategoryTransportNaturality.vocabulary
