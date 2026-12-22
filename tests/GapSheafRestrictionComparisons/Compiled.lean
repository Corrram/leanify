import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting sheaves and comparing representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafRestrictionComparisons/article.tex --lean tests/GapSheafRestrictionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafRestrictionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafRestrictionComparisons "article.tex" "fnv1a64:100ad8853257c9c9" with GapSheafRestrictionComparisons.vocabulary
