import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Matrix objects as biproducts of embedded objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixBiproductRecovery/article.tex --lean tests/GapMatrixBiproductRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixBiproductRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixBiproductRecovery "article.tex" "fnv1a64:c2b3225caa809c59" with GapMatrixBiproductRecovery.vocabulary
