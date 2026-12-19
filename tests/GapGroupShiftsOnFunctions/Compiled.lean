import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The translation action on monoid valued functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupShiftsOnFunctions/article.tex --lean tests/GapGroupShiftsOnFunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupShiftsOnFunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupShiftsOnFunctions "article.tex" "fnv1a64:d8d9a2299b4df039" with GapGroupShiftsOnFunctions.vocabulary
