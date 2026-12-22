import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Self descent of the preserved comparison cofork.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonUnitCoforkDescent/article.tex --lean tests/GapComparisonUnitCoforkDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonUnitCoforkDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonUnitCoforkDescent "article.tex" "fnv1a64:aceab325eab90f37" with GapComparisonUnitCoforkDescent.vocabulary
