import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Point maps of a projective chart.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveChartPoints/article.tex --lean tests/GapProjectiveChartPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveChartPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveChartPoints "article.tex" "fnv1a64:092ebbfe68519cdc" with GapProjectiveChartPoints.vocabulary
