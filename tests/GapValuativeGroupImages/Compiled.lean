import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representing a compatible valuation.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuativeGroupImages/article.tex --lean tests/GapValuativeGroupImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuativeGroupImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuativeGroupImages "article.tex" "fnv1a64:cbbb1d02ccdb5e9e" with GapValuativeGroupImages.vocabulary
