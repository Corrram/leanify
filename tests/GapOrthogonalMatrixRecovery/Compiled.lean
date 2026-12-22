import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a map between biproducts from its matrix blocks.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalMatrixRecovery/article.tex --lean tests/GapOrthogonalMatrixRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalMatrixRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalMatrixRecovery "article.tex" "fnv1a64:a789c4bd9585d820" with GapOrthogonalMatrixRecovery.vocabulary
