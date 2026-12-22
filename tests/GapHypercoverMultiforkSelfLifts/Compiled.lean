import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical lift of a hypercover multifork.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverMultiforkSelfLifts/article.tex --lean tests/GapHypercoverMultiforkSelfLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverMultiforkSelfLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverMultiforkSelfLifts "article.tex" "fnv1a64:6ae3a8e5045db084" with GapHypercoverMultiforkSelfLifts.vocabulary
