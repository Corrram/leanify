import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch QA): Free groups and presented groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockQA11/article.tex --lean tests/GapUnblockQA11/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockQA11.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockQA11 "article.tex" "fnv1a64:a8d560ed2e5b4e5a" with GapUnblockQA11.vocabulary
