import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison equivalence for regular sheaves under regular hypotheses.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularSheafComparisonTriangleValues/article.tex --lean tests/GapRegularSheafComparisonTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularSheafComparisonTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularSheafComparisonTriangleValues "article.tex" "fnv1a64:80f6e361145bf947" with GapRegularSheafComparisonTriangleValues.vocabulary
