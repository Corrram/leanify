import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of the additive shift comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialAddShiftArrowValues/article.tex --lean tests/GapDifferentialAddShiftArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialAddShiftArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialAddShiftArrowValues "article.tex" "fnv1a64:ada151646e4ef79b" with GapDifferentialAddShiftArrowValues.vocabulary
