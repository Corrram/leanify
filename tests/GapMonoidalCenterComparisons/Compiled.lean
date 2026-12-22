import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associativity and units in the monoidal center.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalCenterComparisons/article.tex --lean tests/GapMonoidalCenterComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalCenterComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalCenterComparisons "article.tex" "fnv1a64:d95dc60c2ee08500" with GapMonoidalCenterComparisons.vocabulary
