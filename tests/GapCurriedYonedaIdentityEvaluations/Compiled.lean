import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation at the identity in the curried Yoneda comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurriedYonedaIdentityEvaluations/article.tex --lean tests/GapCurriedYonedaIdentityEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurriedYonedaIdentityEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurriedYonedaIdentityEvaluations "article.tex" "fnv1a64:e1e4e1a6a37c3fb2" with GapCurriedYonedaIdentityEvaluations.vocabulary
