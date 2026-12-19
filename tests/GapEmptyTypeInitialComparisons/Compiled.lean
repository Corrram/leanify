import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial types.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmptyTypeInitialComparisons/article.tex --lean tests/GapEmptyTypeInitialComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmptyTypeInitialComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmptyTypeInitialComparisons "article.tex" "fnv1a64:290de78785ef09b8" with GapEmptyTypeInitialComparisons.vocabulary
