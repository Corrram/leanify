import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prime ideals on a homogeneous chart.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomogeneousChartCorrespondence/article.tex --lean tests/GapHomogeneousChartCorrespondence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomogeneousChartCorrespondence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomogeneousChartCorrespondence "article.tex" "fnv1a64:779ac03829832d64" with GapHomogeneousChartCorrespondence.vocabulary
