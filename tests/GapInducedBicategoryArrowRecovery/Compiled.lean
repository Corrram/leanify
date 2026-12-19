import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A one-cell lifted to an induced bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedBicategoryArrowRecovery/article.tex --lean tests/GapInducedBicategoryArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedBicategoryArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedBicategoryArrowRecovery "article.tex" "fnv1a64:4be6b24388b9cb01" with GapInducedBicategoryArrowRecovery.vocabulary
