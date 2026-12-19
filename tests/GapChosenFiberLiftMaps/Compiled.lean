import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting an arrow into a chosen fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenFiberLiftMaps/article.tex --lean tests/GapChosenFiberLiftMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenFiberLiftMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenFiberLiftMaps "article.tex" "fnv1a64:fb09de46465cf784" with GapChosenFiberLiftMaps.vocabulary
