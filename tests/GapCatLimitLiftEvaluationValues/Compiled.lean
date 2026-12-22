import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal lift of a cone of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatLimitLiftEvaluationValues/article.tex --lean tests/GapCatLimitLiftEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatLimitLiftEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatLimitLiftEvaluationValues "article.tex" "fnv1a64:eebb81f95380639f" with GapCatLimitLiftEvaluationValues.vocabulary
