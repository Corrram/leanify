import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intertwining maps on pure tensors.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorIntertwiners/article.tex --lean tests/GapTensorIntertwiners/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorIntertwiners.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorIntertwiners "article.tex" "fnv1a64:767bd2f27278b971" with GapTensorIntertwiners.vocabulary
