import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shifts of Hom complex cocycles.
Regenerate the pin with

    lake exe leanify prepare tests/GapCocycleShiftTransport/article.tex --lean tests/GapCocycleShiftTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCocycleShiftTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCocycleShiftTransport "article.tex" "fnv1a64:52a2d0dc696851e8" with GapCocycleShiftTransport.vocabulary
