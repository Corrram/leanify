import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coequalization in an orthogonal reflection step.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalStepCoequalizations/article.tex --lean tests/GapOrthogonalStepCoequalizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalStepCoequalizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalStepCoequalizations "article.tex" "fnv1a64:7c96cd7841da479e" with GapOrthogonalStepCoequalizations.vocabulary
