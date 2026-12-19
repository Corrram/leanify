import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cocartesian comparison over a base isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongCocartesianComparisonArrowValues/article.tex --lean tests/GapStrongCocartesianComparisonArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongCocartesianComparisonArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongCocartesianComparisonArrowValues "article.tex" "fnv1a64:5fe951e6c6be45df" with GapStrongCocartesianComparisonArrowValues.vocabulary
