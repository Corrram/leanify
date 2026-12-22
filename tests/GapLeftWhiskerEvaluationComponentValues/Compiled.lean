import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation after left whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftWhiskerEvaluationComponentValues/article.tex --lean tests/GapLeftWhiskerEvaluationComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftWhiskerEvaluationComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftWhiskerEvaluationComponentValues "article.tex" "fnv1a64:8e526db01dd1a73a" with GapLeftWhiskerEvaluationComponentValues.vocabulary
