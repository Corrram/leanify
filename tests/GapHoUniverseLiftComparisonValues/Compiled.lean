import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of the categorical and object maps for the hom universe lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapHoUniverseLiftComparisonValues/article.tex --lean tests/GapHoUniverseLiftComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHoUniverseLiftComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHoUniverseLiftComparisonValues "article.tex" "fnv1a64:ae88369d6c7c39b2" with GapHoUniverseLiftComparisonValues.vocabulary
