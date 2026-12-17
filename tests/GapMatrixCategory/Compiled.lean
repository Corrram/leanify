import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The embedding into the matrix category.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixCategory/article.tex --lean tests/GapMatrixCategory/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixCategory.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixCategory "article.tex" "fnv1a64:4c17df9fe49e8f5f" with GapMatrixCategory.vocabulary
