import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projections of the end representing a Day internal hom.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayInternalHomEvaluation/article.tex --lean tests/GapDayInternalHomEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayInternalHomEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayInternalHomEvaluation "article.tex" "fnv1a64:ff8b6b342fa1d55c" with GapDayInternalHomEvaluation.vocabulary
