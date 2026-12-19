import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homogeneous ideals from affine chart points.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousChartIdeals/article.tex --lean tests/GapHomogeneousChartIdeals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousChartIdeals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousChartIdeals "article.tex" "fnv1a64:7fc26ea04e91d09b" with GapHomogeneousChartIdeals.vocabulary
