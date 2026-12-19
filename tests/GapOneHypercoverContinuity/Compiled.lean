import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): One-hypercovers and continuity.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneHypercoverContinuity/article.tex --lean tests/GapOneHypercoverContinuity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneHypercoverContinuity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneHypercoverContinuity "article.tex" "fnv1a64:5ac7738ce273924a" with GapOneHypercoverContinuity.vocabulary
