import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triple overlaps and basic affine charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeChartRotations/article.tex --lean tests/GapSchemeChartRotations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeChartRotations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeChartRotations "article.tex" "fnv1a64:d9731a513e34ef4e" with GapSchemeChartRotations.vocabulary
