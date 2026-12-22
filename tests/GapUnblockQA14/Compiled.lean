import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch QA): Fractional ideals, adjoined roots.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockQA14/article.tex --lean tests/GapUnblockQA14/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockQA14.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockQA14 "article.tex" "fnv1a64:214e54c25cdc5f11" with GapUnblockQA14.vocabulary
