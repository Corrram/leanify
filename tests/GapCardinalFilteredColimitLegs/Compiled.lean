import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of the cocone on filtered subdiagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapCardinalFilteredColimitLegs/article.tex --lean tests/GapCardinalFilteredColimitLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCardinalFilteredColimitLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCardinalFilteredColimitLegs "article.tex" "fnv1a64:ee336a57c9cd2c46" with GapCardinalFilteredColimitLegs.vocabulary
