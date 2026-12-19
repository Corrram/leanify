import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Basis filtration of an infinite algebraic extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraicBasisFiltration/article.tex --lean tests/GapAlgebraicBasisFiltration/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraicBasisFiltration.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraicBasisFiltration "article.tex" "fnv1a64:5d6cdc5500f1cab1" with GapAlgebraicBasisFiltration.vocabulary
