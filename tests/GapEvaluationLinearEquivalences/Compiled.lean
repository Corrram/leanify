import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial linearity.
Regenerate the pin with

    lake exe leanify prepare tests/GapEvaluationLinearEquivalences/article.tex --lean tests/GapEvaluationLinearEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEvaluationLinearEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEvaluationLinearEquivalences "article.tex" "fnv1a64:6d7cd777ecbe4b5a" with GapEvaluationLinearEquivalences.vocabulary
