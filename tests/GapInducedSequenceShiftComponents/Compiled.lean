import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a shift in the induced sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedSequenceShiftComponents/article.tex --lean tests/GapInducedSequenceShiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedSequenceShiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedSequenceShiftComponents "article.tex" "fnv1a64:6c2c4c9d70c12919" with GapInducedSequenceShiftComponents.vocabulary
