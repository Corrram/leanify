import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composition comparison on matrix categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixCompositeFunctorComponents/article.tex --lean tests/GapMatrixCompositeFunctorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixCompositeFunctorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixCompositeFunctorComponents "article.tex" "fnv1a64:889b3a6386dec223" with GapMatrixCompositeFunctorComponents.vocabulary
