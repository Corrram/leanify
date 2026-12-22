import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation after viewing a bifunctor as a profunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapProfunctorEvaluationValues/article.tex --lean tests/GapProfunctorEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProfunctorEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProfunctorEvaluationValues "article.tex" "fnv1a64:1b8a241011e35593" with GapProfunctorEvaluationValues.vocabulary
