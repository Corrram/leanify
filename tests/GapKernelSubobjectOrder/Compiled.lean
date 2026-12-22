import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The order on subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelSubobjectOrder/article.tex --lean tests/GapKernelSubobjectOrder/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelSubobjectOrder.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelSubobjectOrder "article.tex" "fnv1a64:55778e0fc44bcb04" with GapKernelSubobjectOrder.vocabulary
