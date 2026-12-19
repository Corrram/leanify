import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An isomorphism from the tensor unit induces one from the unit action.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorUnitActionValues/article.tex --lean tests/GapTensorUnitActionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorUnitActionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorUnitActionValues "article.tex" "fnv1a64:b517e61d11181355" with GapTensorUnitActionValues.vocabulary
