import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The commutation sign of two integer shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegerShiftCommutationSigns/article.tex --lean tests/GapIntegerShiftCommutationSigns/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegerShiftCommutationSigns.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegerShiftCommutationSigns "article.tex" "fnv1a64:3b1f546e395a24f9" with GapIntegerShiftCommutationSigns.vocabulary
