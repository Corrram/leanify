import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): square matrices over a ring of the article: the complement of an adjacency matrix, the reverse characteristic polynomial, the discriminant, Hadamard, totally unimodular, irreducible and primitive matrices, orthogonal rows, separating matrices, swap and transvection matrices, stably finite rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixAlgebra/article.tex --lean tests/GapMatrixAlgebra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixAlgebra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixAlgebra "article.tex" "fnv1a64:170943960168609d" with GapMatrixAlgebra.vocabulary
