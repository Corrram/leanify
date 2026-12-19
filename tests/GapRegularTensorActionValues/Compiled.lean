import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Untwisting the tensor of the regular action with a group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularTensorActionValues/article.tex --lean tests/GapRegularTensorActionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularTensorActionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularTensorActionValues "article.tex" "fnv1a64:7301c66dc5108430" with GapRegularTensorActionValues.vocabulary
