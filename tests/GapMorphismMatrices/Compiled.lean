import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Index sets of matrices.
Regenerate the pin with

    lake exe leanify prepare tests/GapMorphismMatrices/article.tex --lean tests/GapMorphismMatrices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMorphismMatrices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMorphismMatrices "article.tex" "fnv1a64:5cde3ebbc53aa4f4" with GapMorphismMatrices.vocabulary
