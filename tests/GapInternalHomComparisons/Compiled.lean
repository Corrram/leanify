import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison maps for internal homs.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalHomComparisons/article.tex --lean tests/GapInternalHomComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalHomComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalHomComparisons "article.tex" "fnv1a64:4d91eaa5b318ad0b" with GapInternalHomComparisons.vocabulary
