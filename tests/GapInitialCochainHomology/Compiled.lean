import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Degree zero of a cochain complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialCochainHomology/article.tex --lean tests/GapInitialCochainHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialCochainHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialCochainHomology "article.tex" "fnv1a64:68d49863d583fcda" with GapInitialCochainHomology.vocabulary
