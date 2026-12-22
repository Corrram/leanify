import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shift comparisons for cochain bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainBifunctorShifts/article.tex --lean tests/GapCochainBifunctorShifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainBifunctorShifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainBifunctorShifts "article.tex" "fnv1a64:80e306a492f7d3ea" with GapCochainBifunctorShifts.vocabulary
