import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The derived unit and counit from the two composite derived functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedAdjunctionArrowValues/article.tex --lean tests/GapDerivedAdjunctionArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedAdjunctionArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedAdjunctionArrowValues "article.tex" "fnv1a64:05f975d23a142af2" with GapDerivedAdjunctionArrowValues.vocabulary
