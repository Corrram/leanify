import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison equivalence for coherent sheaves under coherent hypotheses.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoherentSheafComparisonTriangleValues/article.tex --lean tests/GapCoherentSheafComparisonTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoherentSheafComparisonTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoherentSheafComparisonTriangleValues "article.tex" "fnv1a64:bde38ac8a7e456bd" with GapCoherentSheafComparisonTriangleValues.vocabulary
