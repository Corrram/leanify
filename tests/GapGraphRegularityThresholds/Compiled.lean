import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing graph regularity thresholds.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphRegularityThresholds/article.tex --lean tests/GapGraphRegularityThresholds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphRegularityThresholds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphRegularityThresholds "article.tex" "fnv1a64:dad66598b48406af" with GapGraphRegularityThresholds.vocabulary
