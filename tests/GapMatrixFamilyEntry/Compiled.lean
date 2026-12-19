import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object in a chosen position of a finite formal sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixFamilyEntry/article.tex --lean tests/GapMatrixFamilyEntry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixFamilyEntry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixFamilyEntry "article.tex" "fnv1a64:3153ec02c60b2af5" with GapMatrixFamilyEntry.vocabulary
