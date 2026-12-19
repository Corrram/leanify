import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action of a localization functor on a shifted localized hom.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallHomShiftComparisonValues/article.tex --lean tests/GapSmallHomShiftComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallHomShiftComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallHomShiftComparisonValues "article.tex" "fnv1a64:52f456ce151a4185" with GapSmallHomShiftComparisonValues.vocabulary
