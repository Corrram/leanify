import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The tensor coproduct of commutative algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeAlgebraCoproducts/article.tex --lean tests/GapCommutativeAlgebraCoproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeAlgebraCoproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeAlgebraCoproducts "article.tex" "fnv1a64:958323d09edcaacb" with GapCommutativeAlgebraCoproducts.vocabulary
