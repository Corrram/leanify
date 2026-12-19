import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring the sides of a liftable square.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenDiagonalFactors/article.tex --lean tests/GapChosenDiagonalFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenDiagonalFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenDiagonalFactors "article.tex" "fnv1a64:6918c2245a3caec0" with GapChosenDiagonalFactors.vocabulary
