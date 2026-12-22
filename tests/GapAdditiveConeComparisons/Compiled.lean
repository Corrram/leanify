import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping cones under additive functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveConeComparisons/article.tex --lean tests/GapAdditiveConeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveConeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveConeComparisons "article.tex" "fnv1a64:bc415b26e5b9acf9" with GapAdditiveConeComparisons.vocabulary
