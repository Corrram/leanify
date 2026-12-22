import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translations of continuous functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousCoinducedActions/article.tex --lean tests/GapContinuousCoinducedActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousCoinducedActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousCoinducedActions "article.tex" "fnv1a64:092ec6f90473524d" with GapContinuousCoinducedActions.vocabulary
