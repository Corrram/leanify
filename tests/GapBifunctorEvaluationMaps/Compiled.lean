import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of curried bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorEvaluationMaps/article.tex --lean tests/GapBifunctorEvaluationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorEvaluationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorEvaluationMaps "article.tex" "fnv1a64:d8a212eea8652f42" with GapBifunctorEvaluationMaps.vocabulary
