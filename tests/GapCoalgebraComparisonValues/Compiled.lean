import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the comparison coalgebra recovers the original left adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraComparisonValues/article.tex --lean tests/GapCoalgebraComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraComparisonValues "article.tex" "fnv1a64:aa4969b4964e5c81" with GapCoalgebraComparisonValues.vocabulary
