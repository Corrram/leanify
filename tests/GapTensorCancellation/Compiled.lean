import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling inverse tensor factors.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorCancellation/article.tex --lean tests/GapTensorCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorCancellation "article.tex" "fnv1a64:398130c2be69dca4" with GapTensorCancellation.vocabulary
