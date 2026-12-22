import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of an induced one-cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedBicategoryArrows/article.tex --lean tests/GapInducedBicategoryArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedBicategoryArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedBicategoryArrows "article.tex" "fnv1a64:d92c7b97ee8be157" with GapInducedBicategoryArrows.vocabulary
