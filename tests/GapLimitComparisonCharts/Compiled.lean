import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local limit cones on the comparison charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitComparisonCharts/article.tex --lean tests/GapLimitComparisonCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitComparisonCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitComparisonCharts "article.tex" "fnv1a64:2c2e257d4618a071" with GapLimitComparisonCharts.vocabulary
