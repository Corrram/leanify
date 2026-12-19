import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Both sides of a square after forgetting the arrow properties.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedArrowForgetfulComponents/article.tex --lean tests/GapRestrictedArrowForgetfulComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedArrowForgetfulComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedArrowForgetfulComponents "article.tex" "fnv1a64:2971fbd1c1534564" with GapRestrictedArrowForgetfulComponents.vocabulary
