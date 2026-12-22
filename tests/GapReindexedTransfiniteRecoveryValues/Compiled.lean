import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery from a reindexed transfinite composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedTransfiniteRecoveryValues/article.tex --lean tests/GapReindexedTransfiniteRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedTransfiniteRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedTransfiniteRecoveryValues "article.tex" "fnv1a64:55112060b6893270" with GapReindexedTransfiniteRecoveryValues.vocabulary
