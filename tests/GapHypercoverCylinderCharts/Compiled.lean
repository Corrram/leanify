import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring the maps of a hypercover cylinder.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverCylinderCharts/article.tex --lean tests/GapHypercoverCylinderCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverCylinderCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverCylinderCharts "article.tex" "fnv1a64:e77af16e050174c7" with GapHypercoverCylinderCharts.vocabulary
