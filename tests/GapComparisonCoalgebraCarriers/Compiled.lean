import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison coalgebras of an adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonCoalgebraCarriers/article.tex --lean tests/GapComparisonCoalgebraCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonCoalgebraCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonCoalgebraCarriers "article.tex" "fnv1a64:f3694613f605a925" with GapComparisonCoalgebraCarriers.vocabulary
