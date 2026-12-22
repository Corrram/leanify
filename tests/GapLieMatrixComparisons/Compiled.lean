import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changes of basis in matrix Lie algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieMatrixComparisons/article.tex --lean tests/GapLieMatrixComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieMatrixComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieMatrixComparisons "article.tex" "fnv1a64:3a1a2d2628a67d6a" with GapLieMatrixComparisons.vocabulary
