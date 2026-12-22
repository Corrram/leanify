import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universe change of a localized arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallHomUniverseComparisonValues/article.tex --lean tests/GapSmallHomUniverseComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallHomUniverseComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallHomUniverseComparisonValues "article.tex" "fnv1a64:ccaa521e30ee7c61" with GapSmallHomUniverseComparisonValues.vocabulary
