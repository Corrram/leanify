import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensoring the regular representation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularTensorModels/article.tex --lean tests/GapRegularTensorModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularTensorModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularTensorModels "article.tex" "fnv1a64:399246c30448c1b0" with GapRegularTensorModels.vocabulary
