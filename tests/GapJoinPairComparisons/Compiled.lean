import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition in both variables of a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinPairComparisons/article.tex --lean tests/GapJoinPairComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinPairComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinPairComparisons "article.tex" "fnv1a64:ee8725a55f480c58" with GapJoinPairComparisons.vocabulary
