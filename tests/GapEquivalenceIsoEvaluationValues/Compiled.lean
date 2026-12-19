import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the isomorphism induced by an equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalenceIsoEvaluationValues/article.tex --lean tests/GapEquivalenceIsoEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalenceIsoEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalenceIsoEvaluationValues "article.tex" "fnv1a64:cd1b9d9b7ca36f56" with GapEquivalenceIsoEvaluationValues.vocabulary
