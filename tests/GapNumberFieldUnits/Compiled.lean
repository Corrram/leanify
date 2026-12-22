import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fundamental systems of units.
Regenerate the pin with

    lake exe leanify prepare tests/GapNumberFieldUnits/article.tex --lean tests/GapNumberFieldUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNumberFieldUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNumberFieldUnits "article.tex" "fnv1a64:9629b318cf71bc4b" with GapNumberFieldUnits.vocabulary
