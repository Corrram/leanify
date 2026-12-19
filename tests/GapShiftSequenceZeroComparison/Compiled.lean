import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The zero comparison of a shift sequence is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftSequenceZeroComparison/article.tex --lean tests/GapShiftSequenceZeroComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftSequenceZeroComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftSequenceZeroComparison "article.tex" "fnv1a64:97582e2ba67b4259" with GapShiftSequenceZeroComparison.vocabulary
