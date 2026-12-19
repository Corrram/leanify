import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport on complements by group actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapStabilizerActions/article.tex --lean tests/GapStabilizerActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStabilizerActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStabilizerActions "article.tex" "fnv1a64:62e580fba5c24d1a" with GapStabilizerActions.vocabulary
