import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects in the additive extension to matrices.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrixLiftValues/article.tex --lean tests/GapMatrixLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrixLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrixLiftValues "article.tex" "fnv1a64:3d0d9990d76cc5a2" with GapMatrixLiftValues.vocabulary
