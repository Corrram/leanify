import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Positions by sort.
Regenerate the pin with

    lake exe leanify prepare tests/GapPolynomialFunctorPositions/article.tex --lean tests/GapPolynomialFunctorPositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPolynomialFunctorPositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPolynomialFunctorPositions "article.tex" "fnv1a64:bb21e8999a4672a1" with GapPolynomialFunctorPositions.vocabulary
