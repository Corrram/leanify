import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery from the final segment transfinite composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinalSegmentTransfiniteRecoveryValues/article.tex --lean tests/GapFinalSegmentTransfiniteRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinalSegmentTransfiniteRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinalSegmentTransfiniteRecoveryValues "article.tex" "fnv1a64:219593d48ebd9203" with GapFinalSegmentTransfiniteRecoveryValues.vocabulary
