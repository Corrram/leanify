import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating additive equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveCategoryEvaluation/article.tex --lean tests/GapAdditiveCategoryEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveCategoryEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveCategoryEvaluation "article.tex" "fnv1a64:a3ca97e3f483170a" with GapAdditiveCategoryEvaluation.vocabulary
