import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shifts and their comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftData/article.tex --lean tests/GapShiftData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftData "article.tex" "fnv1a64:9504fdf593b503b3" with GapShiftData.vocabulary
