import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of the zero shift comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialZeroShiftArrowValues/article.tex --lean tests/GapDifferentialZeroShiftArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialZeroShiftArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialZeroShiftArrowValues "article.tex" "fnv1a64:705a3126ed84ea79" with GapDifferentialZeroShiftArrowValues.vocabulary
