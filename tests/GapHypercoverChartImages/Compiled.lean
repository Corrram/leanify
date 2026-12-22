import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of overlap projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverChartImages/article.tex --lean tests/GapHypercoverChartImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverChartImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverChartImages "article.tex" "fnv1a64:73d20d05055c155d" with GapHypercoverChartImages.vocabulary
