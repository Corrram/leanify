import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the conditions on a restricted pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverBaseChangeForgetValues/article.tex --lean tests/GapOverBaseChangeForgetValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverBaseChangeForgetValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverBaseChangeForgetValues "article.tex" "fnv1a64:43d90a9745528c7b" with GapOverBaseChangeForgetValues.vocabulary
