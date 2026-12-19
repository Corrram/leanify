import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating pullbacks of functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapEvaluatedPullbacks/article.tex --lean tests/GapEvaluatedPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEvaluatedPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEvaluatedPullbacks "article.tex" "fnv1a64:d05c31203272fe5f" with GapEvaluatedPullbacks.vocabulary
