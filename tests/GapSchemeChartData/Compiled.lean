import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Gluing indices and affine charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeChartData/article.tex --lean tests/GapSchemeChartData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeChartData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeChartData "article.tex" "fnv1a64:273f8469c9130910" with GapSchemeChartData.vocabulary
