import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through strongly cocartesian lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongCocartesianFactorizations/article.tex --lean tests/GapStrongCocartesianFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongCocartesianFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongCocartesianFactorizations "article.tex" "fnv1a64:8c00a8da3d1c3f04" with GapStrongCocartesianFactorizations.vocabulary
