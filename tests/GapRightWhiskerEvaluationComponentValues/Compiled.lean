import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation after right whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightWhiskerEvaluationComponentValues/article.tex --lean tests/GapRightWhiskerEvaluationComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightWhiskerEvaluationComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightWhiskerEvaluationComponentValues "article.tex" "fnv1a64:31db2531cf2618b9" with GapRightWhiskerEvaluationComponentValues.vocabulary
