import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch QA): Affine subspaces, the general linear group.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockQA1/article.tex --lean tests/GapUnblockQA1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockQA1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockQA1 "article.tex" "fnv1a64:22891817dff1e1a8" with GapUnblockQA1.vocabulary
