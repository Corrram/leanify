import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure map and intersections of projective charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveChartIntersections/article.tex --lean tests/GapProjectiveChartIntersections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveChartIntersections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveChartIntersections "article.tex" "fnv1a64:832d80916fe10139" with GapProjectiveChartIntersections.vocabulary
