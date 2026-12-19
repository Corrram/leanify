import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of the hypercover multifork.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverMultiforkLegs/article.tex --lean tests/GapHypercoverMultiforkLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverMultiforkLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverMultiforkLegs "article.tex" "fnv1a64:631c58891ddda843" with GapHypercoverMultiforkLegs.vocabulary
