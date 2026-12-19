import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stages in a splitting field construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplittingTowerStages/article.tex --lean tests/GapSplittingTowerStages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplittingTowerStages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplittingTowerStages "article.tex" "fnv1a64:e1ea3ce21c1d487b" with GapSplittingTowerStages.vocabulary
