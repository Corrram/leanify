import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseEvaluationPairs/article.tex --lean tests/GapInverseEvaluationPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseEvaluationPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseEvaluationPairs "article.tex" "fnv1a64:07a52ec383135012" with GapInverseEvaluationPairs.vocabulary
