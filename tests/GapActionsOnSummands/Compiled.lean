import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Acting on disjoint sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionsOnSummands/article.tex --lean tests/GapActionsOnSummands/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionsOnSummands.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionsOnSummands "article.tex" "fnv1a64:07a6bdc78358e689" with GapActionsOnSummands.vocabulary
