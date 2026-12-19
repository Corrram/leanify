import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two descriptions of coinduction.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoinductionComparisons/article.tex --lean tests/GapCoinductionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoinductionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoinductionComparisons "article.tex" "fnv1a64:6d6b47607744884c" with GapCoinductionComparisons.vocabulary
