import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pulling back homogeneous fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveChartPullbacks/article.tex --lean tests/GapProjectiveChartPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveChartPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveChartPullbacks "article.tex" "fnv1a64:24102a8fa427a062" with GapProjectiveChartPullbacks.vocabulary
