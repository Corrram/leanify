import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing generator sets by rank.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupRankComparisons/article.tex --lean tests/GapFreeGroupRankComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupRankComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupRankComparisons "article.tex" "fnv1a64:7fb6eebc8233ea53" with GapFreeGroupRankComparisons.vocabulary
