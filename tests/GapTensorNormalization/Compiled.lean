import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normal forms of tensor expressions.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorNormalization/article.tex --lean tests/GapTensorNormalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorNormalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorNormalization "article.tex" "fnv1a64:36315887d72bf69d" with GapTensorNormalization.vocabulary
