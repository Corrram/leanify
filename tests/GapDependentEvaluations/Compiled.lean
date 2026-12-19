import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of dependent adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentEvaluations/article.tex --lean tests/GapDependentEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentEvaluations "article.tex" "fnv1a64:9e0bb5d0c4d2d00f" with GapDependentEvaluations.vocabulary
