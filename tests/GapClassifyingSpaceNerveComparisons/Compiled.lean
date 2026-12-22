import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The nerve of a group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassifyingSpaceNerveComparisons/article.tex --lean tests/GapClassifyingSpaceNerveComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassifyingSpaceNerveComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassifyingSpaceNerveComparisons "article.tex" "fnv1a64:4cf1e06a808527ce" with GapClassifyingSpaceNerveComparisons.vocabulary
