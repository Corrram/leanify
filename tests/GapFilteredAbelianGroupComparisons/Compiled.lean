import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered colimits of commutative groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredAbelianGroupComparisons/article.tex --lean tests/GapFilteredAbelianGroupComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredAbelianGroupComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredAbelianGroupComparisons "article.tex" "fnv1a64:cbad8aa1f537d21f" with GapFilteredAbelianGroupComparisons.vocabulary
