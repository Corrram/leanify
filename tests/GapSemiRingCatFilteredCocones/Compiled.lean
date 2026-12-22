import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered cocones of semirings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemiRingCatFilteredCocones/article.tex --lean tests/GapSemiRingCatFilteredCocones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemiRingCatFilteredCocones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemiRingCatFilteredCocones "article.tex" "fnv1a64:8ef99c8b78321116" with GapSemiRingCatFilteredCocones.vocabulary
