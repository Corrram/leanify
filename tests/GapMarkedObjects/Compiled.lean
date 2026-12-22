import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commuting actions and marked elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedObjects/article.tex --lean tests/GapMarkedObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedObjects "article.tex" "fnv1a64:d805c1d7723c53d0" with GapMarkedObjects.vocabulary
