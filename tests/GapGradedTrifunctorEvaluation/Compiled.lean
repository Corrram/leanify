import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a trifunctor on a triple grading.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTrifunctorEvaluation/article.tex --lean tests/GapGradedTrifunctorEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTrifunctorEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTrifunctorEvaluation "article.tex" "fnv1a64:5ac28e331b8f722b" with GapGradedTrifunctorEvaluation.vocabulary
