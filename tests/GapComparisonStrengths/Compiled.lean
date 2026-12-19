import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Neutral comparisons and rounding modes.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonStrengths/article.tex --lean tests/GapComparisonStrengths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonStrengths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonStrengths "article.tex" "fnv1a64:40fed25a00f2d22c" with GapComparisonStrengths.vocabulary
