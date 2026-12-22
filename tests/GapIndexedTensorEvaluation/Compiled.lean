import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of indexed tensor products.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedTensorEvaluation/article.tex --lean tests/GapIndexedTensorEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedTensorEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedTensorEvaluation "article.tex" "fnv1a64:464d8db0b38dfc6e" with GapIndexedTensorEvaluation.vocabulary
