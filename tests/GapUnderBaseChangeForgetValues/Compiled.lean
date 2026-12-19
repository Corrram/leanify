import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the conditions on a restricted pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderBaseChangeForgetValues/article.tex --lean tests/GapUnderBaseChangeForgetValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderBaseChangeForgetValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderBaseChangeForgetValues "article.tex" "fnv1a64:fa76dfdc27cc633f" with GapUnderBaseChangeForgetValues.vocabulary
