import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of families and sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftFamilies/article.tex --lean tests/GapShiftFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftFamilies "article.tex" "fnv1a64:1ff67dfeb5d2ffd9" with GapShiftFamilies.vocabulary
