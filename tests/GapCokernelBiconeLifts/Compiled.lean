import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cokernel conditions on binary bicones.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokernelBiconeLifts/article.tex --lean tests/GapCokernelBiconeLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokernelBiconeLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokernelBiconeLifts "article.tex" "fnv1a64:e2f9188600e5cf79" with GapCokernelBiconeLifts.vocabulary
