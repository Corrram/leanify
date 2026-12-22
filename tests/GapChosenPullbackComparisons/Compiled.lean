import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projections of the induced map of chosen pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenPullbackComparisons/article.tex --lean tests/GapChosenPullbackComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenPullbackComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenPullbackComparisons "article.tex" "fnv1a64:624a5de9c12180ba" with GapChosenPullbackComparisons.vocabulary
