import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): transfinite successor targets.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteSuccessorTargets/article.tex --lean tests/GapTransfiniteSuccessorTargets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteSuccessorTargets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteSuccessorTargets "article.tex" "fnv1a64:6fae83b9b33e0d66" with GapTransfiniteSuccessorTargets.vocabulary
