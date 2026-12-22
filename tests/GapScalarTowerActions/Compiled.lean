import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms and scalar actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapScalarTowerActions/article.tex --lean tests/GapScalarTowerActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScalarTowerActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScalarTowerActions "article.tex" "fnv1a64:42811484e68bb4a8" with GapScalarTowerActions.vocabulary
