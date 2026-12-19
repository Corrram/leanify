import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): transfinite cell successor comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteCellSuccessorComparisons/article.tex --lean tests/GapTransfiniteCellSuccessorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteCellSuccessorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteCellSuccessorComparisons "article.tex" "fnv1a64:e86df725b6a89e97" with GapTransfiniteCellSuccessorComparisons.vocabulary
