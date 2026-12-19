import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coalgebra descent for a singleton family.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraDescentComparisonValues/article.tex --lean tests/GapCoalgebraDescentComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraDescentComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraDescentComparisonValues "article.tex" "fnv1a64:7573065074451e2c" with GapCoalgebraDescentComparisonValues.vocabulary
