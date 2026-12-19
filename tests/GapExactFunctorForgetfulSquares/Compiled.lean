import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two ways to forget exactness.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactFunctorForgetfulSquares/article.tex --lean tests/GapExactFunctorForgetfulSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactFunctorForgetfulSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactFunctorForgetfulSquares "article.tex" "fnv1a64:230af284227c0823" with GapExactFunctorForgetfulSquares.vocabulary
