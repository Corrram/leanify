import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Continuity at a limit stage.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousSegmentColimits/article.tex --lean tests/GapContinuousSegmentColimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousSegmentColimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousSegmentColimits "article.tex" "fnv1a64:b7746bcab72bfe18" with GapContinuousSegmentColimits.vocabulary
