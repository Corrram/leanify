import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Each point lies in the image of its selected affine chart.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineChartLifts/article.tex --lean tests/GapAffineChartLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineChartLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineChartLifts "article.tex" "fnv1a64:2baa7042f8300af3" with GapAffineChartLifts.vocabulary
