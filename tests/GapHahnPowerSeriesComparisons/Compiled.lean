import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Power series as Hahn series.
Regenerate the pin with

    lake exe leanify prepare tests/GapHahnPowerSeriesComparisons/article.tex --lean tests/GapHahnPowerSeriesComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHahnPowerSeriesComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHahnPowerSeriesComparisons "article.tex" "fnv1a64:819a3db0e9a50cf2" with GapHahnPowerSeriesComparisons.vocabulary
