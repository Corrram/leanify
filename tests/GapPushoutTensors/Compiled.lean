import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor comparisons for pushout squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutTensors/article.tex --lean tests/GapPushoutTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutTensors "article.tex" "fnv1a64:d50cc3b1f982638c" with GapPushoutTensors.vocabulary
