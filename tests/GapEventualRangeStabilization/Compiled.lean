import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Attainment of eventual ranges.
Regenerate the pin with

    lake exe leanify prepare tests/GapEventualRangeStabilization/article.tex --lean tests/GapEventualRangeStabilization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEventualRangeStabilization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEventualRangeStabilization "article.tex" "fnv1a64:df39695628bfc977" with GapEventualRangeStabilization.vocabulary
