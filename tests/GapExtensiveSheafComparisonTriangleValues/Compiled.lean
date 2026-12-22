import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison equivalence for coherent sheaves under extensive hypotheses.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensiveSheafComparisonTriangleValues/article.tex --lean tests/GapExtensiveSheafComparisonTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensiveSheafComparisonTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensiveSheafComparisonTriangleValues "article.tex" "fnv1a64:44d5c1da0b64bd50" with GapExtensiveSheafComparisonTriangleValues.vocabulary
