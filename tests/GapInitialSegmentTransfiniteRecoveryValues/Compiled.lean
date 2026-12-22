import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery from the initial segment transfinite composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialSegmentTransfiniteRecoveryValues/article.tex --lean tests/GapInitialSegmentTransfiniteRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialSegmentTransfiniteRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialSegmentTransfiniteRecoveryValues "article.tex" "fnv1a64:12d8f86a99c6aef7" with GapInitialSegmentTransfiniteRecoveryValues.vocabulary
