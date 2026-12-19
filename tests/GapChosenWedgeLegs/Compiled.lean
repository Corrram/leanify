import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dinaturality of chosen projections and inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenWedgeLegs/article.tex --lean tests/GapChosenWedgeLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenWedgeLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenWedgeLegs "article.tex" "fnv1a64:5aeb9da19dd95208" with GapChosenWedgeLegs.vocabulary
