import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stabilizers and residue field actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationRamificationActions/article.tex --lean tests/GapValuationRamificationActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationRamificationActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationRamificationActions "article.tex" "fnv1a64:ba704d0e27385efa" with GapValuationRamificationActions.vocabulary
