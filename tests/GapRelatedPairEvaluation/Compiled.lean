import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation on related arguments.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelatedPairEvaluation/article.tex --lean tests/GapRelatedPairEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelatedPairEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelatedPairEvaluation "article.tex" "fnv1a64:2ec766a869315000" with GapRelatedPairEvaluation.vocabulary
