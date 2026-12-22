import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component at zero of the induced shift sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedZeroShiftComponents/article.tex --lean tests/GapInducedZeroShiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedZeroShiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedZeroShiftComponents "article.tex" "fnv1a64:78f57565a3501b2c" with GapInducedZeroShiftComponents.vocabulary
