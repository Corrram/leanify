import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine representatives of points on Weierstrass curves.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurveCharts/article.tex --lean tests/GapCurveCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurveCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurveCharts "article.tex" "fnv1a64:417cf6028ba38d8a" with GapCurveCharts.vocabulary
