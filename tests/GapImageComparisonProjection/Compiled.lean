import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The image comparison respects the inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageComparisonProjection/article.tex --lean tests/GapImageComparisonProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageComparisonProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageComparisonProjection "article.tex" "fnv1a64:5fcf18393176a752" with GapImageComparisonProjection.vocabulary
