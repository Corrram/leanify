import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Listing the support of a family.
Regenerate the pin with

    lake exe leanify prepare tests/GapSupportMultisetData/article.tex --lean tests/GapSupportMultisetData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSupportMultisetData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSupportMultisetData "article.tex" "fnv1a64:6421e98391c22bae" with GapSupportMultisetData.vocabulary
