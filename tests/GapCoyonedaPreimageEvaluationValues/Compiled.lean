import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The preimage of a transformation under co-Yoneda.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaPreimageEvaluationValues/article.tex --lean tests/GapCoyonedaPreimageEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaPreimageEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaPreimageEvaluationValues "article.tex" "fnv1a64:d09a8048aa819d1c" with GapCoyonedaPreimageEvaluationValues.vocabulary
