import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Retracts of weak limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakLimitRetracts/article.tex --lean tests/GapWeakLimitRetracts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakLimitRetracts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakLimitRetracts "article.tex" "fnv1a64:783c329a9f6e38b8" with GapWeakLimitRetracts.vocabulary
