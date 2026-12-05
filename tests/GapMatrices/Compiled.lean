import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): square matrices over a ring, indexed by a finite type or of a given size (`Matrix I I R`): determinant, trace, transpose, Hermitian matrices, the adjugate and the characteristic polynomial.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrices/article.tex --lean tests/GapMatrices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrices "article.tex" "fnv1a64:5f133d921abf9ecc" with GapMatrices.vocabulary
