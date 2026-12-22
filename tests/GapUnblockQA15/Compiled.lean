import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch QA): Witt vectors and p-adic numbers.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockQA15/article.tex --lean tests/GapUnblockQA15/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockQA15.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockQA15 "article.tex" "fnv1a64:3f61e762f612d814" with GapUnblockQA15.vocabulary
